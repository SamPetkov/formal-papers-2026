module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Graph-Structured Multiple Risk Control via Iterative Score Thresholding",
Hexagon 2612.01051v1 (30 November 2026), https://hexagonmath.org/2612.01051v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/multirisk-dag-lean/tree/057c9e5bc11d43a2172bc567cdeacb096b2f16a1
-/

public import Papers.multirisk_dag.Part04

/-!
# Graph-Structured Multiple Risk Control via Iterative Score Thresholding (Part 5)

Part 5 of 10 of the Lean 4 formalization of Hexagon `2612.01051v1`.
-/

namespace Papers.multirisk_dag

@[expose] public section

open scoped BigOperators
open Filter Topology
namespace SolveAll.GraphStructuredMultipleRiskControl
section SignedAndMultiLevelSection

/-- **Lemma L4.5 (`multiLevel_nonvacuity`)**: Under repaired budget condition (LB1)-(LB4),
    `lamMin j < Γ_j^{(1)} ≤ Γ_j^{(2k-1)}` for all `j` and all `k ≥ 1`. -/
lemma multiLevel_nonvacuity {m n : ℕ} (G : DAG m) (Φ : RecMonotoneGate G)
    {S V : Fin (n + 1) → Fin m → ℝ} {lamMin lamMax Vmin Vmax β : Fin m → ℝ}
    (hdom : ∀ j, lamMin j ≤ lamMax j)
    (hSmin : ∀ i j, lamMin j < S i j) (hSmax : ∀ i j, S i j ≤ lamMax j)
    (hVmin_pos : ∀ j, 0 < Vmin j) (hVmin : ∀ i j, Vmin j ≤ V i j)
    (hVmax : ∀ i j, V i j ≤ Vmax j) (hβ : ∀ j, 0 ≤ β j)
    (hbud : ∀ j, β j / Vmin j + ∑ u ∈ G.anc j, β u / Vmin u < 1) (j : Fin m) :
    let A := (Φ.toMonotoneActivation S).toBimonotone
    ∀ k : ℤ, 1 ≤ k →
      lamMin j < symOddOracle G S V A lamMin lamMax Vmax β j 1 ∧
      symOddOracle G S V A lamMin lamMax Vmax β j 1 ≤
        symOddOracle G S V A lamMin lamMax Vmax β j k := by
  classical
  intro A k hk
  have hV0 : ∀ i j, 0 ≤ V i j := fun i j => le_trans (le_of_lt (hVmin_pos j)) (hVmin i j)
  refine ⟨?_, symOddOracle_mono G S V A lamMin lamMax Vmax β hdom hV0 hVmax j hk⟩
  have hNpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set Γ1 : Fin m → ℝ := fun u => symOddOracle G S V A lamMin lamMax Vmax β u 1
  set Γ2 : Fin m → ℝ := fun u => symOddOracle G S V A lamMin lamMax Vmax β u 2
  have h12 : ∀ u, Γ1 u ≤ Γ2 u :=
    fun u => symOddOracle_mono_step G S V A lamMin lamMax Vmax β hdom hV0 hVmax u 1
  have hΓ1_eq : ∀ u, Γ1 u = genInv Finset.univ (fun r => S r u)
      (fun r => iteZero (recReach G Φ S r Γ2 u) (V r u / ((n : ℝ) + 1)))
      0 (lamMin u) (lamMax u) (β u) := by
    intro u; dsimp only [Γ1, Γ2]
    rw [symOddOracle_eq]
    have h0 : ((1 - 1 : ℤ) : ℝ) * (Vmax u / ((n : ℝ) + 1)) = 0 := by norm_num
    simp only [h0, sub_zero]
    rfl
  -- For every u, evalRisk at Γ1 u (using Γ2 ancestors) ≤ β u, hence failure fraction at Γ1 ≤ β u
  -- / Vmin u
  have hfail_u : ∀ u : Fin m,
      ((Finset.univ.filter (fun i : Fin (n + 1) => recReach G Φ S i Γ1 u ∧ Γ1 u < S i u)).card :
        ℝ) /
        ((n : ℝ) + 1) ≤ β u / Vmin u := by
    intro u
    have heval : evalRisk Finset.univ (fun r => S r u)
        (fun r => iteZero (recReach G Φ S r Γ2 u) (V r u / ((n : ℝ) + 1))) 0 (Γ1 u) ≤ β u := by
      rw [hΓ1_eq u]
      refine eval_genInv_le (hdom u) ?_
      rw [evalRisk_lossOf_eq, zero_add]
      have hz : ∀ r, lossOf (recReach G Φ S r Γ2 u) (S r u) (lamMax u) (V r u) = 0 := by
        intro r; unfold lossOf; simp [not_lt_of_ge (hSmax r u)]
      simp [hz, hβ u]
    rw [evalRisk_lossOf_eq, zero_add] at heval
    have hlo : Vmin u * ((Finset.univ.filter (fun i : Fin (n + 1) =>
          recReach G Φ S i Γ1 u ∧ Γ1 u < S i u)).card : ℝ) ≤
        ∑ i : Fin (n + 1), lossOf (recReach G Φ S i Γ2 u) (S i u) (Γ1 u) (V i u) := by
      have hconst : ∑ _i ∈ Finset.univ.filter (fun i : Fin (n + 1) =>
          recReach G Φ S i Γ1 u ∧ Γ1 u < S i u), Vmin u =
          Vmin u * ((Finset.univ.filter (fun i : Fin (n + 1) =>
          recReach G Φ S i Γ1 u ∧ Γ1 u < S i u)).card : ℝ) := by
        simp [nsmul_eq_mul, mul_comm]
      rw [← hconst]
      calc ∑ _i ∈ Finset.univ.filter (fun i : Fin (n + 1) => recReach G Φ S i Γ1 u ∧ Γ1 u < S i u),
        Vmin u
          ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => recReach G Φ S i Γ1 u ∧ Γ1 u < S i u),
              lossOf (recReach G Φ S i Γ2 u) (S i u) (Γ1 u) (V i u) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hcond := (Finset.mem_filter.mp hi).2
            have hR2 : recReach G Φ S i Γ2 u := recReach_mono G Φ (fun w _ => h12 w) hcond.1
            unfold lossOf; simp [hR2, hcond.2, hVmin i u]
        _ ≤ ∑ i : Fin (n + 1), lossOf (recReach G Φ S i Γ2 u) (S i u) (Γ1 u) (V i u) :=
            Finset.sum_le_univ_sum_of_nonneg fun i => lossOf_nonneg (hV0 i u)
    have hdiv := div_le_div_of_nonneg_right hlo (le_of_lt hNpos)
    rw [mul_div_assoc] at hdiv
    rw [le_div_iff₀ (hVmin_pos u)]
    linarith
  have hcover : Finset.univ.filter (fun i : Fin (n + 1) => ¬recReach G Φ S i Γ1 j) ⊆
      (G.anc j).biUnion (fun u =>
        Finset.univ.filter (fun i : Fin (n + 1) => recReach G Φ S i Γ1 u ∧ Γ1 u < S i u)) := by
    intro i hi
    obtain ⟨u, hu, hRu, hgt⟩ := backward_walk_false G Φ (Finset.mem_filter.mp hi).2
    exact Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hRu, hgt⟩⟩
  have hcard_not : ((Finset.univ.filter (fun i : Fin (n + 1) => ¬recReach G Φ S i Γ1 j)).card : ℝ) /
      ((n : ℝ) + 1) ≤ ∑ u ∈ G.anc j, β u / Vmin u := by
    have h1 : (Finset.univ.filter (fun i : Fin (n + 1) => ¬recReach G Φ S i Γ1 j)).card ≤
        ∑ u ∈ G.anc j, (Finset.univ.filter (fun i : Fin (n + 1) =>
          recReach G Φ S i Γ1 u ∧ Γ1 u < S i u)).card :=
      le_trans (Finset.card_le_card hcover) Finset.card_biUnion_le
    have h1R : ((Finset.univ.filter (fun i : Fin (n + 1) => ¬recReach G Φ S i Γ1 j)).card : ℝ) ≤
        ∑ u ∈ G.anc j, ((Finset.univ.filter (fun i : Fin (n + 1) =>
          recReach G Φ S i Γ1 u ∧ Γ1 u < S i u)).card : ℝ) := by exact_mod_cast h1
    calc ((Finset.univ.filter (fun i : Fin (n + 1) => ¬recReach G Φ S i Γ1 j)).card : ℝ) /
      ((n : ℝ) + 1)
        ≤ (∑ u ∈ G.anc j, ((Finset.univ.filter (fun i : Fin (n + 1) =>
            recReach G Φ S i Γ1 u ∧ Γ1 u < S i u)).card : ℝ)) / ((n : ℝ) + 1) :=
          div_le_div_of_nonneg_right h1R (le_of_lt hNpos)
      _ = ∑ u ∈ G.anc j, ((Finset.univ.filter (fun i : Fin (n + 1) =>
            recReach G Φ S i Γ1 u ∧ Γ1 u < S i u)).card : ℝ) / ((n : ℝ) + 1) := finset_sum_div _ _ _
      _ ≤ ∑ u ∈ G.anc j, β u / Vmin u := Finset.sum_le_sum fun u _ => hfail_u u
  have hcard_sum : (Finset.univ.filter (fun i : Fin (n + 1) => recReach G Φ S i Γ1 j)).card +
      (Finset.univ.filter (fun i : Fin (n + 1) => ¬recReach G Φ S i Γ1 j)).card = n + 1 := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have hreach_frac : β j / Vmin j <
      ((Finset.univ.filter (fun i : Fin (n + 1) => recReach G Φ S i Γ1 j)).card : ℝ) /
        ((n : ℝ) + 1) := by
    have hsumR : ((Finset.univ.filter (fun i : Fin (n + 1) => recReach G Φ S i Γ1 j)).card : ℝ) /
      ((n : ℝ) + 1) +
        ((Finset.univ.filter (fun i : Fin (n + 1) => ¬recReach G Φ S i Γ1 j)).card : ℝ) /
          ((n : ℝ) + 1) = 1 := by
      rw [← add_div]
      have hcast : ((Finset.univ.filter (fun i : Fin (n + 1) => recReach G Φ S i Γ1 j)).card : ℝ) +
          ((Finset.univ.filter (fun i : Fin (n + 1) => ¬recReach G Φ S i Γ1 j)).card : ℝ) =
            (n : ℝ) + 1 := by
        exact_mod_cast hcard_sum
      rw [hcast, div_self (ne_of_gt hNpos)]
    linarith [hbud j]
  have heval_min_gt : β j < evalRisk Finset.univ (fun r => S r j)
      (fun r => iteZero (recReach G Φ S r Γ2 j) (V r j / ((n : ℝ) + 1))) 0 (lamMin j) := by
    rw [evalRisk_lossOf_eq, zero_add]
    have hlo : Vmin j *
      ((Finset.univ.filter (fun i : Fin (n + 1) => recReach G Φ S i Γ1 j)).card : ℝ) ≤
        ∑ i : Fin (n + 1), lossOf (recReach G Φ S i Γ2 j) (S i j) (lamMin j) (V i j) := by
      have hconst : ∑ _i ∈ Finset.univ.filter (fun i : Fin (n + 1) => recReach G Φ S i Γ1 j),
        Vmin j =
          Vmin j *
            ((Finset.univ.filter (fun i : Fin (n + 1) => recReach G Φ S i Γ1 j)).card : ℝ) := by
        simp [nsmul_eq_mul, mul_comm]
      rw [← hconst]
      calc ∑ _i ∈ Finset.univ.filter (fun i : Fin (n + 1) => recReach G Φ S i Γ1 j), Vmin j
          ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => recReach G Φ S i Γ1 j),
              lossOf (recReach G Φ S i Γ2 j) (S i j) (lamMin j) (V i j) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hR2 : recReach G Φ S i Γ2 j :=
              recReach_mono G Φ (fun w _ => h12 w) (Finset.mem_filter.mp hi).2
            unfold lossOf; simp [hR2, hSmin i j, hVmin i j]
        _ ≤ ∑ i : Fin (n + 1), lossOf (recReach G Φ S i Γ2 j) (S i j) (lamMin j) (V i j) :=
            Finset.sum_le_univ_sum_of_nonneg fun i => lossOf_nonneg (hV0 i j)
    have hdiv := div_le_div_of_nonneg_right hlo (le_of_lt hNpos)
    rw [mul_div_assoc] at hdiv
    have hmul : β j < Vmin j * (((Finset.univ.filter (fun i : Fin (n + 1) =>
        recReach G Φ S i Γ1 j)).card : ℝ) / ((n : ℝ) + 1)) :=
      (div_lt_iff₀' (hVmin_pos j)).mp hreach_frac
    linarith
  have hIcc : lamMin j ≤ Γ1 j ∧ Γ1 j ≤ lamMax j := by
    dsimp only [Γ1]; rw [symOddOracle_eq]
    exact genInv_mem_Icc _ _ _ _ (hdom j) _
  have hlt_dom : lamMin j < lamMax j :=
    lt_of_lt_of_le (hSmin ⟨0, Nat.succ_pos n⟩ j) (hSmax ⟨0, Nat.succ_pos n⟩ j)
  rcases eq_or_lt_of_le hIcc.1 with heq | hgt
  · exfalso
    have hlt_max : Γ1 j < lamMax j := by linarith
    have hle_beta : evalRisk Finset.univ (fun r => S r j)
        (fun r => iteZero (recReach G Φ S r Γ2 j) (V r j / ((n : ℝ) + 1))) 0 (Γ1 j) ≤ β j := by
      rw [hΓ1_eq j] at hlt_max ⊢
      exact eval_genInv_le_of_lt_lamMax hlt_max
    rw [← heq] at hle_beta
    linarith
  · exact hgt

/-- Sharp fixed-`t` tightness recursion `h_j(t)` for `MultiLevel` (L4.6):
    `h_j(t) = Vmax j * ∑_{u ∈ anc j} ((t + 1) * Vmax u + h_u(t)) / Vmin u`. -/
noncomputable def hMultiLevel {m : ℕ} (G : DAG m) (Vmin Vmax : Fin m → ℝ) (t : ℕ) (j : Fin m) : ℝ :=
  Vmax j * ∑ u ∈ (G.anc j).attach,
    (((t : ℝ) + 1) * Vmax u.val + hMultiLevel G Vmin Vmax t u.val) / Vmin u.val
termination_by j.val
decreasing_by exact G.anc_lt u.property

lemma hMultiLevel_eq {m : ℕ} (G : DAG m) (Vmin Vmax : Fin m → ℝ) (t : ℕ) (j : Fin m) :
    hMultiLevel G Vmin Vmax t j =
      Vmax j * ∑ u ∈ G.anc j, (((t : ℝ) + 1) * Vmax u + hMultiLevel G Vmin Vmax t u) / Vmin u := by
  conv_lhs => rw [hMultiLevel]
  congr 1
  exact Finset.sum_attach (G.anc j) (fun u =>
    (((t : ℝ) + 1) * Vmax u + hMultiLevel G Vmin Vmax t u) / Vmin u)

/-- **Lemma L4.6 (`multiLevel_jump_bound_fixed_t`)**: Sharp fixed-gap closure WITHOUT `d(j)` blowup!
    Quantifying over all `r : ℤ` simultaneously and using the 1-line enlargement
    `R_u(Γ^{(2r-1)}) → R_u(Γ^{(2r+1)})`, the jump set shifts from `(r, t)` to `(r + 1, t)` (same
    gap `t`!).
    Does not even need (LB3) or (LB4), and handles negative shifted targets unconditionally! -/
lemma multiLevel_jump_bound_fixed_t {m n : ℕ} (G : DAG m) (Φ : RecMonotoneGate G)
    {S V : Fin (n + 1) → Fin m → ℝ} {lamMin lamMax Vmin Vmax β : Fin m → ℝ}
    (hdom : ∀ j, lamMin j ≤ lamMax j)
    (hVmin_pos : ∀ j, 0 < Vmin j) (hVmin : ∀ i j, Vmin j ≤ V i j)
    (hVmax : ∀ i j, V i j ≤ Vmax j)
    (hinj : ∀ j, Function.Injective (fun i => S i j))
    (t : ℕ) (j : Fin m) :
    open Classical in
    let A := (Φ.toMonotoneActivation S).toBimonotone
    ∀ r : ℤ,
      Vmax j * ((Finset.univ.filter (fun i : Fin (n + 1) =>
        recReach G Φ S i (fun u => symOddOracle G S V A lamMin lamMax Vmax β u (r + (t : ℤ))) j ∧
        ¬recReach G Φ S i (fun u => symOddOracle G S V A lamMin lamMax Vmax β u r) j)).card : ℝ) ≤
      hMultiLevel G Vmin Vmax t j := by
  classical
  intro A
  have hV0 : ∀ i j, 0 ≤ V i j := fun i j => le_trans (le_of_lt (hVmin_pos j)) (hVmin i j)
  have hVmax0 : ∀ u, 0 ≤ Vmax u :=
    fun u => le_trans (hV0 ⟨0, Nat.succ_pos n⟩ u) (hVmax ⟨0, Nat.succ_pos n⟩ u)
  have hNpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let Γ : ℤ → Fin m → ℝ := fun k u => symOddOracle G S V A lamMin lamMax Vmax β u k
  have hΓ_eq : ∀ k u, Γ k u = genInv Finset.univ (fun i => S i u)
      (fun i => iteZero (recReach G Φ S i (Γ (k + 1)) u) (V i u / ((n : ℝ) + 1)))
      0 (lamMin u) (lamMax u) (β u - ((k - 1 : ℤ) : ℝ) * (Vmax u / ((n : ℝ) + 1))) := by
    intro k u; dsimp only [Γ]; rw [symOddOracle_eq]; rfl
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    intro r
    rw [hMultiLevel_eq]
    have hr_le : ∀ u, Γ r u ≤ Γ (r + (t : ℤ)) u :=
      fun u => symOddOracle_mono G S V A lamMin lamMax Vmax β hdom hV0 hVmax u (by omega)
    have hr_step : ∀ u, Γ r u ≤ Γ (r + 1) u :=
      fun u => symOddOracle_mono_step G S V A lamMin lamMax Vmax β hdom hV0 hVmax u r
    -- Cover J_j(r, t) by ⋃_{u ∈ anc j} I_u^+(r, t) using L4.4(2) + 1-line enlargement R_u(Γ r) →
    -- R_u(Γ (r+1))
    have hcover : Finset.univ.filter (fun i : Fin (n + 1) =>
        recReach G Φ S i (Γ (r + (t : ℤ))) j ∧ ¬recReach G Φ S i (Γ r) j) ⊆
        (G.anc j).biUnion (fun u => Finset.univ.filter (fun i : Fin (n + 1) =>
          recReach G Φ S i (Γ (r + 1)) u ∧ Γ r u < S i u ∧ S i u ≤ Γ (r + (t : ℤ)) u)) := by
      intro i hi
      rcases (Finset.mem_filter.mp hi).2 with ⟨h1, h0⟩
      obtain ⟨u, hu, hRu, hgt, hle⟩ := backward_walk_diff G Φ (fun w _ => hr_le w) h1 h0
      have hRu' : recReach G Φ S i (Γ (r + 1)) u := recReach_mono G Φ (fun w _ => hr_step w) hRu
      exact Finset.mem_biUnion.mpr ⟨u, hu,
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hRu', hgt, hle⟩⟩
    have hcard_le : ((Finset.univ.filter (fun i : Fin (n + 1) =>
        recReach G Φ S i (Γ (r + (t : ℤ))) j ∧ ¬recReach G Φ S i (Γ r) j)).card : ℝ) ≤
        ∑ u ∈ G.anc j, ((Finset.univ.filter (fun i : Fin (n + 1) =>
          recReach G Φ S i (Γ (r + 1)) u ∧ Γ r u < S i u ∧ S i u ≤ Γ (r + (t : ℤ)) u)).card : ℝ) :=
            by
      exact_mod_cast le_trans (Finset.card_le_card hcover) Finset.card_biUnion_le
    have heach_u : ∀ u ∈ G.anc j,
        ((Finset.univ.filter (fun i : Fin (n + 1) =>
          recReach G Φ S i (Γ (r + 1)) u ∧ Γ r u < S i u ∧ S i u ≤ Γ (r + (t : ℤ)) u)).card : ℝ) ≤
        (((t : ℝ) + 1) * Vmax u + hMultiLevel G Vmin Vmax t u) / Vmin u := by
      intro u hu
      have hΓr_Icc : lamMin u ≤ Γ r u ∧ Γ r u ≤ lamMax u := by
        rw [hΓ_eq]; exact genInv_mem_Icc _ _ _ _ (hdom u) _
      have hΓrt_Icc : lamMin u ≤ Γ (r + (t : ℤ)) u ∧ Γ (r + (t : ℤ)) u ≤ lamMax u := by
        rw [hΓ_eq]; exact genInv_mem_Icc _ _ _ _ (hdom u) _
      rcases eq_or_lt_of_le (hr_le u) with heq | hlt
      · -- Case 1: Γ r u = Γ (r+t) u -> interval empty!
        have hemp : Finset.univ.filter (fun i : Fin (n + 1) =>
            recReach G Φ S i (Γ (r + 1)) u ∧ Γ r u < S i u ∧ S i u ≤ Γ (r + (t : ℤ)) u) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro i _ ⟨_, h1, h2⟩; linarith
        rw [hemp, Finset.card_empty, Nat.cast_zero]
        have hh_nonneg : 0 ≤ hMultiLevel G Vmin Vmax t u := by
          have := ih u (G.anc_lt hu) (r + 1)
          exact le_trans (mul_nonneg (hVmax0 u) (Nat.cast_nonneg _)) this
        exact div_nonneg (add_nonneg (mul_nonneg (by
          positivity) (hVmax0 u)) hh_nonneg) (le_of_lt (hVmin_pos u))
      · -- Case 2: Γ r u < Γ (r+t) u -> automatically Γ r u < lamMax u AND lamMin u < Γ (r+t) u!
        have hlt_max : Γ r u < lamMax u := lt_of_lt_of_le hlt hΓrt_Icc.2
        have hgt_min : lamMin u < Γ (r + (t : ℤ)) u := lt_of_le_of_lt hΓr_Icc.1 hlt
        -- Upper eval at Γ r u (unconditional even for negative shifted budget!)
        have hup : evalRisk Finset.univ (fun i => S i u)
            (fun i => iteZero (recReach G Φ S i (Γ (r + 1)) u) (V i u / ((n : ℝ) + 1))) 0 (Γ r u) ≤
            β u - ((r - 1 : ℤ) : ℝ) * (Vmax u / ((n : ℝ) + 1)) := by
          rw [hΓ_eq r u] at hlt_max ⊢
          exact eval_genInv_le_of_lt_lamMax hlt_max
        -- Lower eval at Γ (r+t) u via tie-free left-limit bound (L2.6)
        have hlo_gt : β u - (((r + (t : ℤ) - 1 : ℤ) : ℝ) * (Vmax u / ((n : ℝ) + 1))) -
          Vmax u / ((n : ℝ) + 1) <
            evalRisk Finset.univ (fun i => S i u)
              (fun i => iteZero (recReach G Φ S i (Γ (r + (t : ℤ) + 1)) u) (V i u / ((n : ℝ) + 1)))
              0 (Γ (r + (t : ℤ)) u) := by
          rw [hΓ_eq (r + (t : ℤ)) u] at hgt_min ⊢
          exact eval_genInv_ge_of_tie_free (I := Finset.univ) (s := fun i => S i u)
            (w := fun i =>
              iteZero (recReach G Φ S i (Γ (r + (t : ℤ) + 1)) u) (V i u / ((n : ℝ) + 1)))
            (c := 0) (lamMin := lamMin u) (lamMax := lamMax u)
            (τ := β u - ((r + (t : ℤ) - 1 : ℤ) : ℝ) * (Vmax u / ((n : ℝ) + 1)))
            (Wmax := Vmax u / ((n : ℝ) + 1))
            (hdom u) (fun r₁ _ r₂ _ h => hinj u h)
            (fun i _ => iteZero_le_of_le (div_nonneg (hVmax0 u) (le_of_lt hNpos))
              (fun _ => div_le_div_of_nonneg_right (hVmax i u) (le_of_lt hNpos)))
            (div_nonneg (hVmax0 u) (le_of_lt hNpos)) hgt_min
        -- Pointwise comparison: Vmin u * 1{I_u^+} ≤ L_u(Γ(r+1), Γ r) - L_u(Γ(r+t+1), Γ(r+t)) +
        -- Vmax u * 1{J_u(r+1, t)}
        have hpt : ∀ i : Fin (n + 1),
            (if recReach G Φ S i (Γ (r + 1)) u ∧ Γ r u < S i u ∧
              S i u ≤ Γ (r + (t : ℤ)) u then Vmin u else 0) ≤
            lossOf (recReach G Φ S i (Γ (r + 1)) u) (S i u) (Γ r u) (V i u) -
            lossOf (recReach G Φ S i (Γ (r + (t : ℤ) + 1)) u) (S i u) (Γ (r + (t : ℤ)) u) (V i u) +
            (if recReach G Φ S i (Γ (r + 1 + (t : ℤ))) u ∧
              ¬recReach G Φ S i (Γ (r + 1)) u then Vmax u else 0) := by
          intro i
          have hidx_eq : r + (t : ℤ) + 1 = r + 1 + (t : ℤ) := by omega
          rw [hidx_eq]
          have hreach_mono : recReach G Φ S i (Γ (r + 1)) u →
            recReach G Φ S i (Γ (r + 1 + (t : ℤ))) u :=
            recReach_mono G Φ fun w _ =>
              symOddOracle_mono G S V A lamMin lamMax Vmax β hdom hV0 hVmax w (by omega)
          unfold lossOf
          by_cases hR1 : recReach G Φ S i (Γ (r + 1)) u
          · have hR2 : recReach G Φ S i (Γ (r + 1 + (t : ℤ))) u := hreach_mono hR1
            by_cases hs1 : Γ r u < S i u
            · by_cases hs2 : Γ (r + (t : ℤ)) u < S i u
              · have hnot : ¬(S i u ≤ Γ (r + (t : ℤ)) u) := not_le_of_gt hs2
                simp [hR1, hR2, hs1, hs2, hnot]
              · have hle : S i u ≤ Γ (r + (t : ℤ)) u := not_lt.mp hs2
                simp [hR1, hR2, hs1, hs2, hle, hVmin i u]
            · have hnot2 : ¬(Γ (r + (t : ℤ)) u < S i u) := fun h2 => hs1 (lt_trans hlt h2)
              simp [hR1, hR2, hs1, hnot2]
          · by_cases hR2 : recReach G Φ S i (Γ (r + 1 + (t : ℤ))) u
            · simp only [hR1, false_and, ↓reduceIte, zero_sub, hR2, not_false_eq_true, and_self]
              split_ifs <;> linarith [hVmax i u, hVmax0 u]
            · simp [hR1, hR2]
        have hsum_pt := Finset.sum_le_sum (s := Finset.univ) fun i _ => hpt i
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum_pt
        have hsum_I : ∑ i : Fin (n + 1),
            (if recReach G Φ S i (Γ (r + 1)) u ∧ Γ r u < S i u ∧
              S i u ≤ Γ (r + (t : ℤ)) u then Vmin u else 0) =
            Vmin u * ((Finset.univ.filter (fun i : Fin (n + 1) =>
              recReach G Φ S i (Γ (r + 1)) u ∧ Γ r u < S i u ∧
                S i u ≤ Γ (r + (t : ℤ)) u)).card : ℝ) := by
          rw [← Finset.sum_filter]; simp [nsmul_eq_mul, mul_comm]
        have hsum_J : ∑ i : Fin (n + 1),
            (if recReach G Φ S i (Γ (r + 1 + (t : ℤ))) u ∧
              ¬recReach G Φ S i (Γ (r + 1)) u then Vmax u else 0) =
            Vmax u * ((Finset.univ.filter (fun i : Fin (n + 1) =>
              recReach G Φ S i (Γ (r + 1 + (t : ℤ))) u ∧
                ¬recReach G Φ S i (Γ (r + 1)) u)).card : ℝ) := by
          rw [← Finset.sum_filter]; simp [nsmul_eq_mul, mul_comm]
        rw [hsum_I, hsum_J] at hsum_pt
        rw [evalRisk_lossOf_eq, zero_add] at hup hlo_gt
        have hdiff_eval :
          (∑ i : Fin (n + 1), lossOf (recReach G Φ S i (Γ (r + 1)) u) (S i u) (Γ r u) (V i u)) -
            (∑ i : Fin (n + 1),
              lossOf (recReach G Φ S i (Γ (r + (t : ℤ) + 1)) u) (S i u) (Γ (r +
              (t : ℤ)) u) (V i u)) <
            ((t : ℝ) + 1) * Vmax u := by
          have h1 :
            (∑ i : Fin (n + 1), lossOf (recReach G Φ S i (Γ (r + 1)) u) (S i u) (Γ r u) (V i u)) /
            ((n : ℝ) + 1) -
              (∑ i : Fin (n + 1),
                lossOf (recReach G Φ S i (Γ (r + (t : ℤ) + 1)) u) (S i u) (Γ (r +
                (t : ℤ)) u) (V i u)) / ((n : ℝ) + 1) <
              (((t : ℝ) + 1) * Vmax u) / ((n : ℝ) + 1) := by
            have hcast1 : ((r - 1 : ℤ) : ℝ) = (r : ℝ) - 1 := by push_cast; ring
            have hcast2 : ((r + (t : ℤ) - 1 : ℤ) : ℝ) = (r : ℝ) + (t : ℝ) - 1 := by push_cast; ring
            rw [hcast1] at hup; rw [hcast2] at hlo_gt
            have halg : (((r : ℝ) + (t : ℝ) - 1) - ((r : ℝ) - 1)) * (Vmax u / ((n : ℝ) + 1)) +
                Vmax u / ((n : ℝ) + 1) = (((t : ℝ) + 1) * Vmax u) / ((n : ℝ) + 1) := by ring
            linarith
          rw [← sub_div] at h1
          exact (div_lt_div_iff_of_pos_right hNpos).mp h1
        have hih_u := ih u (G.anc_lt hu) (r + 1)
        have hmul_le : Vmin u * ((Finset.univ.filter (fun i : Fin (n + 1) =>
            recReach G Φ S i (Γ (r + 1)) u ∧ Γ r u < S i u ∧ S i u ≤ Γ (r + (t : ℤ)) u)).card : ℝ) ≤
            ((t : ℝ) + 1) * Vmax u + hMultiLevel G Vmin Vmax t u := by linarith
        exact (le_div_iff₀' (hVmin_pos u)).mpr hmul_le
    exact mul_le_mul_of_nonneg_left (le_trans hcard_le (Finset.sum_le_sum heach_u)) (hVmax0 j)

/-- **Theorem B2 (`multiLevel_loo_risk_gt`)**: Sharp tie-free `O(1/n)` tightness lower bound for
    `MultiLevel-DAG-MultiRisk` on ALL Class II recursive monotone reachability DAGs (AND, OR,
    k-of-d,
    arbitrary monotone formulas) with closed-form bound `Vmax_j (3(1 + R W_anc(j))^{d(j)} - 1) /
    (n + 1)`. -/
theorem multiLevel_loo_risk_gt {m n : ℕ} (G : DAG m) (Φ : RecMonotoneGate G)
    {S V : Fin (n + 1) → Fin m → ℝ} {lamMin lamMax Vmin Vmax β : Fin m → ℝ} {R : ℝ}
    (hdom : ∀ j, lamMin j ≤ lamMax j)
    (hSmin : ∀ i j, lamMin j < S i j) (hSmax : ∀ i j, S i j ≤ lamMax j)
    (hVmin_pos : ∀ j, 0 < Vmin j) (hVmin : ∀ i j, Vmin j ≤ V i j)
    (hVmax : ∀ i j, V i j ≤ Vmax j) (hβ : ∀ j, 0 ≤ β j)
    (hinj : ∀ j, Function.Injective (fun i => S i j))
    (hbud : ∀ j, β j / Vmin j + ∑ u ∈ G.anc j, β u / Vmin u < 1)
    (hR : ∀ u, Vmax u / Vmin u ≤ R) (hR0 : 0 ≤ R) (j : Fin m) :
    let A := Φ.toMonotoneActivation S
    β j - Vmax j * (3 * (1 + R * (G.ancLayerWidth j : ℝ)) ^ G.depth j - 1) / ((n : ℝ) + 1) <
      (∑ i : Fin (n + 1),
        let lamHat := fun u =>
          multiLevelAlg G (Finset.univ.erase i) ((n : ℝ) + 1) S V A lamMin lamMax Vmax β u 1
        lossOf (recReach G Φ S i lamHat j) (S i j) (lamHat j) (V i j)) / ((n : ℝ) + 1) := by
  classical
  intro A
  have hV0 : ∀ i j, 0 ≤ V i j := fun i j => le_trans (le_of_lt (hVmin_pos j)) (hVmin i j)
  have hVmax0 : ∀ u, 0 ≤ Vmax u :=
    fun u => le_trans (hV0 ⟨0, Nat.succ_pos n⟩ u) (hVmax ⟨0, Nat.succ_pos n⟩ u)
  have hNpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let Γ : ℤ → Fin m → ℝ := fun k u => symOddOracle G S V A.toBimonotone lamMin lamMax Vmax β u k
  have hΓ2_eq : Γ 2 j = genInv Finset.univ (fun r => S r j)
      (fun r => iteZero (recReach G Φ S r (Γ 3) j) (V r j / ((n : ℝ) + 1)))
      0 (lamMin j) (lamMax j) (β j - Vmax j / ((n : ℝ) + 1)) := by
    dsimp only [Γ]
    rw [symOddOracle_eq]
    have hEq1 : ((2 - 1 : ℤ) : ℝ) * (Vmax j / ((n : ℝ) + 1)) = Vmax j / ((n : ℝ) + 1) := by norm_num
    rw [hEq1]; rfl
  have hpt : ∀ i : Fin (n + 1),
      lossOf (recReach G Φ S i (Γ 3) j) (S i j) (Γ 2 j) (V i j) -
        (if recReach G Φ S i (Γ 3) j ∧ ¬recReach G Φ S i (Γ 1) j then Vmax j else 0) ≤
      lossOf (recReach G Φ S i (fun u =>
        multiLevelAlg G (Finset.univ.erase i) ((n : ℝ) + 1) S V A lamMin lamMax Vmax β u 1) j)
        (S i j)
        (multiLevelAlg G (Finset.univ.erase i) ((n : ℝ) + 1) S V A lamMin lamMax Vmax β j 1)
        (V i j) := by
    intro i
    have hsw := signed_sandwich G S V A.toBimonotone lamMin lamMax Vmax β hdom hV0 hVmax i
    have h1 : lossOf (recReach G Φ S i (Γ 1) j) (S i j) (Γ 2 j) (V i j) ≤
        lossOf (recReach G Φ S i (fun u =>
          multiLevelAlg G (Finset.univ.erase i) ((n : ℝ) + 1) S V A lamMin lamMax Vmax β u 1) j)
          (S i j)
          (multiLevelAlg G (Finset.univ.erase i) ((n : ℝ) + 1) S V A lamMin lamMax Vmax β j 1)
          (V i j) :=
      lossOf_mono (hV0 i j) (recReach_mono G Φ fun u _ => (hsw u 1).1) (hsw j 1).2
    have h2 : lossOf (recReach G Φ S i (Γ 3) j) (S i j) (Γ 2 j) (V i j) -
        (if recReach G Φ S i (Γ 3) j ∧ ¬recReach G Φ S i (Γ 1) j then Vmax j else 0) ≤
        lossOf (recReach G Φ S i (Γ 1) j) (S i j) (Γ 2 j) (V i j) := by
      unfold lossOf
      by_cases hR1 : recReach G Φ S i (Γ 1) j
      · have hR3 : recReach G Φ S i (Γ 3) j :=
          recReach_mono G Φ (fun u _ =>
            symOddOracle_mono G S V A.toBimonotone lamMin lamMax Vmax β hdom hV0 hVmax u (by
            omega)) hR1
        simp [hR1, hR3]
      · by_cases hR3 : recReach G Φ S i (Γ 3) j
        · simp only [hR1, hR3, not_false_eq_true, and_self, ↓reduceIte, false_and]
          split_ifs <;> linarith [hVmax i j, hVmax0 j]
        · simp [hR1, hR3]
    linarith
  have hsum_ge := Finset.sum_le_sum (s := Finset.univ) fun i _ => hpt i
  rw [Finset.sum_sub_distrib] at hsum_ge
  have hsum_J : ∑ i : Fin (n + 1),
    (if recReach G Φ S i (Γ 3) j ∧ ¬recReach G Φ S i (Γ 1) j then Vmax j else 0) =
      Vmax j * ((Finset.univ.filter (fun i : Fin (n + 1) =>
        recReach G Φ S i (Γ 3) j ∧ ¬recReach G Φ S i (Γ 1) j)).card : ℝ) := by
    rw [← Finset.sum_filter]; simp [nsmul_eq_mul, mul_comm]
  rw [hsum_J] at hsum_ge
  have hnv := multiLevel_nonvacuity G Φ hdom hSmin hSmax hVmin_pos hVmin hVmax hβ hbud j 2 (by
    omega)
  have hlo_gt : β j - 2 * Vmax j / ((n : ℝ) + 1) <
      (∑ i : Fin (n + 1), lossOf (recReach G Φ S i (Γ 3) j) (S i j) (Γ 2 j) (V i j)) /
        ((n : ℝ) + 1) := by
    have hgt : lamMin j < Γ 2 j := lt_of_lt_of_le hnv.1 hnv.2
    rw [hΓ2_eq] at hgt
    have hstep := eval_genInv_ge_of_tie_free (I := Finset.univ) (s := fun r => S r j)
      (w := fun r => iteZero (recReach G Φ S r (Γ 3) j) (V r j / ((n : ℝ) + 1)))
      (c := 0) (lamMin := lamMin j) (lamMax := lamMax j)
      (τ := β j - Vmax j / ((n : ℝ) + 1)) (Wmax := Vmax j / ((n : ℝ) + 1))
      (hdom j) (fun r₁ _ r₂ _ h => hinj j h)
      (fun r _ => iteZero_le_of_le (div_nonneg (hVmax0 j) (le_of_lt hNpos))
        (fun _ => div_le_div_of_nonneg_right (hVmax r j) (le_of_lt hNpos)))
      (div_nonneg (hVmax0 j) (le_of_lt hNpos)) hgt
    rw [← hΓ2_eq, evalRisk_lossOf_eq, zero_add] at hstep
    have h2 : β j - 2 * Vmax j / ((n : ℝ) + 1) =
      β j - Vmax j / ((n : ℝ) + 1) - Vmax j / ((n : ℝ) + 1) := by ring
    linarith
  have hJ_le := multiLevel_jump_bound_fixed_t G Φ (β := β) hdom hVmin_pos hVmin hVmax hinj 2 j 1
  have hh_rec : ∀ u, hMultiLevel G Vmin Vmax 2 u =
      Vmax u * ∑ w ∈ G.anc u, (3 * Vmax w + hMultiLevel G Vmin Vmax 2 w) / Vmin w := by
    intro u
    rw [hMultiLevel_eq G Vmin Vmax 2 u]
    have h3 : ((2 : ℕ) : ℝ) + 1 = 3 := by norm_num
    simp only [h3]
  have hh_closed := anc_recursion_closed_form G (c := 3) (by
    norm_num) hVmin_pos hVmax0 hR hR0 hh_rec j
  have hdiv_ge := div_le_div_of_nonneg_right hsum_ge (le_of_lt hNpos)
  rw [sub_div] at hdiv_ge
  have hJ_div : Vmax j * ((Finset.univ.filter (fun i : Fin (n + 1) =>
      recReach G Φ S i (Γ 3) j ∧ ¬recReach G Φ S i (Γ 1) j)).card : ℝ) / ((n : ℝ) + 1) ≤
      3 * Vmax j * ((1 + R * (G.ancLayerWidth j : ℝ)) ^ G.depth j - 1) / ((n : ℝ) + 1) :=
    div_le_div_of_nonneg_right (le_trans (by simpa [Γ, A] using hJ_le) hh_closed) (le_of_lt hNpos)
  have hring : 2 * Vmax j / ((n : ℝ) + 1) +
      3 * Vmax j * ((1 + R * (G.ancLayerWidth j : ℝ)) ^ G.depth j - 1) / ((n : ℝ) + 1) =
      Vmax j * (3 * (1 + R * (G.ancLayerWidth j : ℝ)) ^ G.depth j - 1) / ((n : ℝ) + 1) := by ring
  linarith

end SignedAndMultiLevelSection

/-!
## Section 6: Exchangeability Risk-Lifting Wrapper
-/

section ExchangeabilityWrapper

/-- Auxiliary definition `instBorelRealExch`. -/
scoped instance instBorelRealExch : MeasurableSpace ℝ := borelReal

/-- Sample-level bimonotone ancestor-local activation `A.act j z lamP lamM` on single observations
`z : α`. -/
structure SampleBimonotoneActivation {m : ℕ} (G : DAG m) (α : Type*) where
  /-- Activation region for node `j` and sample `z`. -/
  actSet : Fin m → α → Set ((Fin m → ℝ) × (Fin m → ℝ))
  local_anc : ∀ j z lamP₁ lamP₂ lamM₁ lamM₂,
    (∀ u ∈ G.anc j, lamP₁ u = lamP₂ u ∧ lamM₁ u = lamM₂ u) →
    ((lamP₁, lamM₁) ∈ actSet j z ↔ (lamP₂, lamM₂) ∈ actSet j z)
  bimono : ∀ j z lamP₁ lamP₂ lamM₁ lamM₂,
    (∀ u ∈ G.anc j, lamP₁ u ≤ lamP₂ u ∧ lamM₂ u ≤ lamM₁ u) →
    (lamP₁, lamM₁) ∈ actSet j z → (lamP₂, lamM₂) ∈ actSet j z

/-- Evaluation of a `SampleBimonotoneActivation` at `(j, z, lamP, lamM)`. -/
abbrev SampleBimonotoneActivation.act {m : ℕ} {G : DAG m} {α : Type*}
    (A : SampleBimonotoneActivation G α) (j : Fin m) (z : α) (lamP lamM : Fin m → ℝ) : Prop :=
  (lamP, lamM) ∈ A.actSet j z

/-- Sample-level monotone ancestor-local activation `A.act j z lam` on single observations `z :
α`. -/
structure SampleMonotoneActivation {m : ℕ} (G : DAG m) (α : Type*) where
  /-- Activation region for node `j` and sample `z`. -/
  actSet : Fin m → α → Set (Fin m → ℝ)
  local_anc : ∀ j z lam₁ lam₂, (∀ u ∈ G.anc j, lam₁ u = lam₂ u) →
    (lam₁ ∈ actSet j z ↔ lam₂ ∈ actSet j z)
  mono : ∀ j z lam₁ lam₂, (∀ u ∈ G.anc j, lam₁ u ≤ lam₂ u) →
    lam₁ ∈ actSet j z → lam₂ ∈ actSet j z

/-- Evaluation of a `SampleMonotoneActivation` at `(j, z, lam)`. -/
abbrev SampleMonotoneActivation.act {m : ℕ} {G : DAG m} {α : Type*}
    (A : SampleMonotoneActivation G α) (j : Fin m) (z : α) (lam : Fin m → ℝ) : Prop :=
  lam ∈ A.actSet j z

/-- Auxiliary definition `toSampleBimonotone`. -/
def SampleMonotoneActivation.toSampleBimonotone {m : ℕ} {G : DAG m} {α : Type*}
    (A : SampleMonotoneActivation G α) : SampleBimonotoneActivation G α where
  actSet := fun j z => {p | A.act j z p.1}
  local_anc := fun j z _ _ _ _ h => A.local_anc j z _ _ fun u hu => (h u hu).1
  bimono := fun j z _ _ _ _ h => A.mono j z _ _ fun u hu => (h u hu).1

/-- Auxiliary definition `onTuple`. -/
def SampleBimonotoneActivation.onTuple {m : ℕ} {G : DAG m} {α ι : Type*}
    (A : SampleBimonotoneActivation G α) (z : ι → α) : BimonotoneActivation G ι where
  actSet := fun j i => A.actSet j (z i)
  local_anc := fun j i _ _ _ _ h => A.local_anc j (z i) _ _ _ _ h
  bimono := fun j i _ _ _ _ h => A.bimono j (z i) _ _ _ _ h

/-- Auxiliary definition `onTuple`. -/
def SampleMonotoneActivation.onTuple {m : ℕ} {G : DAG m} {α ι : Type*}
    (A : SampleMonotoneActivation G α) (z : ι → α) : MonotoneActivation G ι where
  actSet := fun j i => A.actSet j (z i)
  local_anc := fun j i _ _ h => A.local_anc j (z i) _ _ h
  mono := fun j i _ _ h => A.mono j (z i) _ _ h

/-- Auxiliary definition `toSampleMonotone`. -/
def RecMonotoneGate.toSampleMonotone {m : ℕ} {G : DAG m} (Φ : RecMonotoneGate G) {α : Type*}
    (S : α → Fin m → ℝ) : SampleMonotoneActivation G α where
  actSet := fun j z => {lam | recReach G Φ (fun _ : Unit => S z) () lam j}
  local_anc := fun _ _ _ _ h => recReach_local_anc G Φ h
  mono := fun _ _ _ _ h => recReach_mono G Φ h

lemma RecMonotoneGate.toSampleMonotone_onTuple_eq {m : ℕ} {G : DAG m} (Φ : RecMonotoneGate G)
    {α ι : Type*} (S : α → Fin m → ℝ) (z : ι → α) (j : Fin m) (i : ι) (lam : Fin m → ℝ) :
    (Φ.toSampleMonotone S).act j (z i) lam ↔ recReach G Φ (fun r => S (z r)) i lam j :=
  Iff.rfl

/-- Bijection invariance of `onePassAlg` (L5.1a). -/
lemma onePassAlg_perm_inv {m : ℕ} (G : DAG m) {ι₁ ι₂ : Type*}
    {I₁ : Finset ι₁} {I₂ : Finset ι₂} (e : ι₁ ≃ ι₂) (hI : I₁.map e.toEmbedding = I₂)
    (N : ℝ) {S₁ V₁ : ι₁ → Fin m → ℝ} {S₂ V₂ : ι₂ → Fin m → ℝ}
    (hS : ∀ r ∈ I₁, ∀ j, S₂ (e r) j = S₁ r j)
    (hV : ∀ r ∈ I₁, ∀ j, V₂ (e r) j = V₁ r j)
    (lamMin lamMax Vmax β : Fin m → ℝ) (j : Fin m) :
    onePassAlg G I₁ N S₁ V₁ lamMin lamMax Vmax β j =
      onePassAlg G I₂ N S₂ V₂ lamMin lamMax Vmax β j := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    rw [onePassAlg_eq, onePassAlg_eq]
    refine genInv_perm_inv e hI (fun r hr => hS r hr j) (fun r hr => ?_) _ _ _ _
    have hiff : reachAND G S₂ (e r) (onePassAlg G I₂ N S₂ V₂ lamMin lamMax Vmax β) j ↔
        reachAND G S₁ r (onePassAlg G I₁ N S₁ V₁ lamMin lamMax Vmax β) j := by
      unfold reachAND
      exact forall₂_congr fun u hu => by rw [hS r hr u, ih u (G.anc_lt hu)]
    rw [hV r hr j]
    exact iteZero_congr hiff _

/-- Bijection invariance of `signedEvenAlg` on sample-level activations (L5.1b). -/
lemma signedEvenAlg_perm_inv {m : ℕ} (G : DAG m) {α ι₁ ι₂ : Type*}
    {I₁ : Finset ι₁} {I₂ : Finset ι₂} (e : ι₁ ≃ ι₂) (hI : I₁.map e.toEmbedding = I₂)
    (N : ℝ) (S V : α → Fin m → ℝ) (A : SampleBimonotoneActivation G α)
    {z₁ : ι₁ → α} {z₂ : ι₂ → α} (hz : ∀ r ∈ I₁, z₂ (e r) = z₁ r)
    (lamMin lamMax Vmax β : Fin m → ℝ) (j : Fin m) :
    ∀ k : ℤ,
      signedEvenAlg G I₁ N (fun r => S (z₁ r)) (fun r =>
        V (z₁ r)) (A.onTuple z₁) lamMin lamMax Vmax β j k =
      signedEvenAlg G I₂ N (fun r => S (z₂ r)) (fun r =>
        V (z₂ r)) (A.onTuple z₂) lamMin lamMax Vmax β j k := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    intro k
    rw [signedEvenAlg_eq, signedEvenAlg_eq]
    refine genInv_perm_inv e hI (fun r hr => by rw [hz r hr]) (fun r hr => ?_) _ _ _ _
    have hiff : A.act j (z₂ (e r))
        (fun u =>
          signedEvenAlg G I₂ N (fun r => S (z₂ r)) (fun r =>
          V (z₂ r)) (A.onTuple z₂) lamMin lamMax Vmax β u (k + 1))
        (fun u =>
          signedEvenAlg G I₂ N (fun r => S (z₂ r)) (fun r =>
          V (z₂ r)) (A.onTuple z₂) lamMin lamMax Vmax β u (1 - k)) ↔
        A.act j (z₁ r)
        (fun u =>
          signedEvenAlg G I₁ N (fun r => S (z₁ r)) (fun r =>
          V (z₁ r)) (A.onTuple z₁) lamMin lamMax Vmax β u (k + 1))
        (fun u =>
          signedEvenAlg G I₁ N (fun r => S (z₁ r)) (fun r =>
          V (z₁ r)) (A.onTuple z₁) lamMin lamMax Vmax β u (1 - k)) := by
      rw [hz r hr]
      exact A.local_anc j (z₁ r) _ _ _ _ fun u hu =>
        ⟨(ih u (G.anc_lt hu) (k + 1)).symm, (ih u (G.anc_lt hu) (1 - k)).symm⟩
    rw [hz r hr]
    exact iteZero_congr hiff _

/-- Equiv from `Fin n` to `Fin (n + 1)`? Instead map `Finset.univ : Finset (Fin n)` via
`Fin.castSucc`
    onto `Finset.univ.erase (Fin.last n)` using a concrete helper bijection on `Finset`. -/
lemma erase_last_eq_map_castSucc (n : ℕ) :
    (Finset.univ : Finset (Fin n)).map Fin.castSuccEmb =
      (Finset.univ : Finset (Fin (n + 1))).erase (Fin.last n) := by
  ext x
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase, and_true,
    Fin.castSuccEmb_apply]
  constructor
  · rintro ⟨r, rfl⟩
    exact Fin.castSucc_ne_last r
  · intro hne
    exact ⟨x.castPred hne, Fin.castSucc_castPred x hne⟩

/-- Bijection invariance for `genInv` on an arbitrary embedding `f : ι₁ ↪ ι₂` with `I₁.map f =
I₂`. -/
lemma genInv_map_emb {ι₁ ι₂ : Type*} {I₁ : Finset ι₁} {I₂ : Finset ι₂} (f : ι₁ ↪ ι₂)
    (hI : I₁.map f = I₂)
    {s₁ w₁ : ι₁ → ℝ} {s₂ w₂ : ι₂ → ℝ}
    (hs : ∀ r ∈ I₁, s₂ (f r) = s₁ r) (hw : ∀ r ∈ I₁, w₂ (f r) = w₁ r)
    (c lamMin lamMax τ : ℝ) :
    genInv I₁ s₁ w₁ c lamMin lamMax τ = genInv I₂ s₂ w₂ c lamMin lamMax τ := by
  classical
  subst hI
  have heval : ∀ lam, evalRisk I₁ s₁ w₁ c lam = evalRisk (I₁.map f) s₂ w₂ c lam := by
    intro lam; unfold evalRisk; congr 1
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun r hr => by simp [hs r hr, hw r hr]
  have hB : breakpoints I₁ s₁ lamMin lamMax = breakpoints (I₁.map f) s₂ lamMin lamMax := by
    unfold breakpoints; congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_map]
    constructor
    · rintro ⟨⟨r, hr, rfl⟩, h1, h2⟩
      exact ⟨⟨f r, ⟨r, hr, rfl⟩, hs r hr⟩, h1, h2⟩
    · rintro ⟨⟨y, ⟨r, hr, rfl⟩, rfl⟩, h1, h2⟩
      exact ⟨⟨r, hr, (hs r hr).symm⟩, h1, h2⟩
  unfold genInv; congr 1; unfold feasibleBreakpoints; simp only [hB, heval]

lemma onePassAlg_erase_last_eq_cal {m n : ℕ} (G : DAG m)
    (S V : Fin (n + 1) → Fin m → ℝ) (lamMin lamMax Vmax β : Fin m → ℝ) (j : Fin m) :
    onePassAlg G Finset.univ ((n : ℝ) + 1) (fun r : Fin n => S r.castSucc) (fun r : Fin n =>
      V r.castSucc)
      lamMin lamMax Vmax β j =
    onePassAlg G (Finset.univ.erase (Fin.last n)) ((n : ℝ) + 1) S V lamMin lamMax Vmax β j := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    rw [onePassAlg_eq, onePassAlg_eq]
    apply genInv_map_emb Fin.castSuccEmb (erase_last_eq_map_castSucc n)
    · intro r _; rfl
    · intro r _
      have hiff : reachAND G S r.castSucc
          (onePassAlg G (Finset.univ.erase (Fin.last n)) ((n : ℝ) + 1) S V lamMin lamMax Vmax β) j ↔
          reachAND G (fun r : Fin n => S r.castSucc) r
          (onePassAlg G Finset.univ ((n : ℝ) + 1) (fun r : Fin n => S r.castSucc)
            (fun r : Fin n => V r.castSucc) lamMin lamMax Vmax β) j := by
        unfold reachAND
        exact forall₂_congr fun u hu => by rw [ih u (G.anc_lt hu)]
      exact iteZero_congr hiff _

lemma signedEvenAlg_erase_last_eq_cal {m n : ℕ} (G : DAG m) {α : Type*}
    (S V : α → Fin m → ℝ) (A : SampleBimonotoneActivation G α)
    (z : Fin (n + 1) → α) (lamMin lamMax Vmax β : Fin m → ℝ) (j : Fin m) :
    ∀ k : ℤ,
      signedEvenAlg G Finset.univ ((n : ℝ) + 1) (fun r : Fin n => S (z r.castSucc))
        (fun r : Fin n => V (z r.castSucc)) (A.onTuple (fun r : Fin n => z r.castSucc))
        lamMin lamMax Vmax β j k =
      signedEvenAlg G (Finset.univ.erase (Fin.last n)) ((n : ℝ) + 1)
        (fun r => S (z r)) (fun r => V (z r)) (A.onTuple z) lamMin lamMax Vmax β j k := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    intro k
    rw [signedEvenAlg_eq, signedEvenAlg_eq]
    apply genInv_map_emb Fin.castSuccEmb (erase_last_eq_map_castSucc n)
    · intro r _; rfl
    · intro r _
      have hiff : A.act j (z r.castSucc)
          (fun u => signedEvenAlg G (Finset.univ.erase (Fin.last n)) ((n : ℝ) + 1)
            (fun r => S (z r)) (fun r => V (z r)) (A.onTuple z) lamMin lamMax Vmax β u (k + 1))
          (fun u => signedEvenAlg G (Finset.univ.erase (Fin.last n)) ((n : ℝ) + 1)
            (fun r => S (z r)) (fun r => V (z r)) (A.onTuple z) lamMin lamMax Vmax β u (1 - k)) ↔
          A.act j (z r.castSucc)
          (fun u => signedEvenAlg G Finset.univ ((n : ℝ) + 1) (fun r : Fin n => S (z r.castSucc))
            (fun r : Fin n => V (z r.castSucc)) (A.onTuple (fun r : Fin n => z r.castSucc))
            lamMin lamMax Vmax β u (k + 1))
          (fun u => signedEvenAlg G Finset.univ ((n : ℝ) + 1) (fun r : Fin n => S (z r.castSucc))
            (fun r : Fin n => V (z r.castSucc)) (A.onTuple (fun r : Fin n => z r.castSucc))
            lamMin lamMax Vmax β u (1 - k)) :=
        A.local_anc j (z r.castSucc) _ _ _ _ fun u hu =>
          ⟨(ih u (G.anc_lt hu) (k + 1)).symm, (ih u (G.anc_lt hu) (1 - k)).symm⟩
      exact iteZero_congr hiff _

/-- Generic exchangeability averaging theorem: if a loss functional `F : (Fin (n+1) → α) → Fin
(n+1) → ℝ`
    satisfies `F (z ∘ swap i last) last = F z i`, then under any exchangeable law `P`,
    `E[F Z last] = E[(∑ i, F Z i) / (n + 1)]`. -/
lemma exchangeable_expect_eq_loo_avg {Ω α : Type*} [MeasurableSpace Ω]
    {P : ProbSpace Ω} {n : ℕ} {Z : Ω → Fin (n + 1) → α} (hExch : IsExchangeable P Z)
    (F : (Fin (n + 1) → α) → Fin (n + 1) → ℝ)
    (hswap : ∀ z i, F (fun r => z (Equiv.swap i (Fin.last n) r)) (Fin.last n) = F z i)
    (hbm : ∀ i, IsBoundedMeasurable (fun ω => F (Z ω) i)) :
    P.E (fun ω => F (Z ω) (Fin.last n)) =
      P.E (fun ω => (∑ i : Fin (n + 1), F (Z ω) i) / ((n : ℝ) + 1)) := by
  have hNpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hNne : ((n : ℝ) + 1) ≠ 0 := ne_of_gt hNpos
  have heach : ∀ i : Fin (n + 1), P.E (fun ω => F (Z ω) i) = P.E (fun ω => F (Z ω) (Fin.last n)) :=
    by
    intro i
    have h1 := hExch (Equiv.swap i (Fin.last n)) (fun z => F z (Fin.last n)) (hbm (Fin.last n))
      (by simpa only [hswap] using hbm i)
    simpa only [hswap] using h1
  have hsum_bm : IsBoundedMeasurable (fun ω => ∑ i : Fin (n + 1), F (Z ω) i) :=
    IsBoundedMeasurable.finset_sum Finset.univ fun i _ => hbm i
  have hdiv_eq : (fun ω => (∑ i : Fin (n + 1), F (Z ω) i) / ((n : ℝ) + 1)) =
      fun ω => (((n : ℝ) + 1)⁻¹) * ∑ i : Fin (n + 1), F (Z ω) i := by
    ext ω; ring
  rw [hdiv_eq, P.E_smul _ hsum_bm, P.E_finset_sum Finset.univ (fun i _ => hbm i)]
  have hsum_const : (∑ i : Fin (n + 1), P.E (fun ω => F (Z ω) i)) =
      ((n : ℝ) + 1) * P.E (fun ω => F (Z ω) (Fin.last n)) := by
    rw [Finset.sum_congr rfl fun i _ => heach i]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum_const]
  field_simp [hNne]

/-- Borel measurability of `onePassAlg` (L5.2a). -/
lemma onePassAlg_measurable {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (G : DAG m)
    {ι : Type*} [Finite ι] (I : Finset ι) (N : ℝ)
    {S V : Ω → ι → Fin m → ℝ} {lamMin lamMax Vmax β : Fin m → ℝ}
    (hdom : ∀ j, lamMin j ≤ lamMax j)
    (hS : ∀ r j, Measurable (fun ω => S ω r j))
    (hV : ∀ r j, Measurable (fun ω => V ω r j)) (j : Fin m) :
    Measurable (fun ω => onePassAlg G I N (S ω) (V ω) lamMin lamMax Vmax β j) := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have heq : (fun ω => onePassAlg G I N (S ω) (V ω) lamMin lamMax Vmax β j) =
        fun ω => genInv I (fun r => S ω r j)
          (fun r =>
            iteZero (reachAND G (S ω) r (onePassAlg G I N (S ω) (V ω) lamMin lamMax Vmax β) j)
            (V ω r j / N))
          (Vmax j / N) (lamMin j) (lamMax j) (β j) := by
      ext ω; exact onePassAlg_eq G I N (S ω) (V ω) lamMin lamMax Vmax β j
    rw [heq]
    refine genInv_measurable I _ _ _ _ (hdom j) (fun r => hS r j) (fun r => ?_)
    have hact_meas :
      MeasurableSet
      {ω | reachAND G (S ω) r (onePassAlg G I N (S ω) (V ω) lamMin lamMax Vmax β) j} := by
      have hset : {ω | reachAND G (S ω) r (onePassAlg G I N (S ω) (V ω) lamMin lamMax Vmax β) j} =
          ⋂ u ∈ G.anc j, {ω | S ω r u ≤ onePassAlg G I N (S ω) (V ω) lamMin lamMax Vmax β u} := by
        ext ω; simp [reachAND]
      rw [hset]
      exact Finset.measurableSet_biInter (G.anc j) fun u hu =>
        measurableSet_le_real (hS r u) (ih u (G.anc_lt hu))
    unfold iteZero
    have hdiv : Measurable (fun ω => V ω r j / N) := by
      simpa [div_eq_mul_inv, mul_comm] using measurable_const_mul_real N⁻¹ (hV r j)
    let : DecidablePred (fun ω =>
      reachAND G (S ω) r (onePassAlg G I N (S ω) (V ω) lamMin lamMax Vmax β) j) :=
      fun ω => Classical.propDecidable _
    exact measurable_ite_real hact_meas hdiv measurable_const

/-- Measurability of `recReach` for any measurable threshold vector `lam : Ω → Fin m → ℝ`. -/
lemma measurableSet_recReach {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (G : DAG m)
    (Φ : RecMonotoneGate G) {S : Ω → Fin m → ℝ} {lam : Ω → Fin m → ℝ}
    (hS : ∀ u, Measurable (fun ω => S ω u))
    (hlam : ∀ u, Measurable (fun ω => lam ω u)) (j : Fin m) :
    MeasurableSet {ω | evalRecBool G Φ j (fun u =>
      @decide (S ω u ≤ lam ω u) (Classical.propDecidable _)) = true} := by
  -- Express as finite union over the finite set of true Boolean inputs x : Fin m → Bool
  let TrueInputs : Finset (Fin m → Bool) := Finset.univ.filter (fun x => evalRecBool G Φ j x = true)
  have hset :
    {ω | evalRecBool G Φ j (fun u => @decide (S ω u ≤ lam ω u) (Classical.propDecidable _)) =
    true} =
      ⋃ x ∈ TrueInputs, ⋂ u : Fin m,
        if x u = true then {ω | S ω u ≤ lam ω u} else {ω | lam ω u < S ω u} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, TrueInputs, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro htr
      refine ⟨fun u => @decide (S ω u ≤ lam ω u) (Classical.propDecidable _), htr, fun u => ?_⟩
      by_cases h : S ω u ≤ lam ω u
      · simp [h]
      · simp [h, lt_of_not_ge h]
    · rintro ⟨x, hx, hmatch⟩
      have heq : (fun u => @decide (S ω u ≤ lam ω u) (Classical.propDecidable _)) = x := by
        ext u
        have hu := hmatch u
        cases hxu : x u
        · simp only [hxu, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq] at hu
          simp [not_le_of_gt hu]
        · simp only [hxu, ↓reduceIte, Set.mem_ofPred_eq] at hu
          simp [hu]
      rw [heq]; exact hx
  rw [hset]
  refine Finset.measurableSet_biUnion TrueInputs fun x _ => MeasurableSet.iInter fun u => ?_
  split_ifs
  · exact measurableSet_le_real (hS u) (hlam u)
  · exact measurableSet_lt_real (hlam u) (hS u)

/-- **Theorem Exch-A1 (`onePass_expected_risk_le`)**: Exact finite-sample distribution-free expected
    risk control `E[V_j * 1{E_j(λ̂(Z_{1:n}))}] ≤ β_j` for `OnePass-DAG-MultiRisk` on ALL AND-DAGs
    under ANY exchangeable probability space `P`. -/
theorem onePass_expected_risk_le {Ω α : Type*} [MeasurableSpace Ω] {m n : ℕ} (G : DAG m)
    (P : ProbSpace Ω) (Z : Ω → Fin (n + 1) → α) (hExch : IsExchangeable P Z)
    (S V : α → Fin m → ℝ) (lamMin lamMax Vmax β : Fin m → ℝ)
    (hSmeas : ∀ i j, Measurable (fun ω => S (Z ω i) j))
    (hVmeas : ∀ i j, Measurable (fun ω => V (Z ω i) j))
    (hdom : ∀ j, lamMin j ≤ lamMax j)
    (hSmax : ∀ ω i j, S (Z ω i) j ≤ lamMax j)
    (hV0 : ∀ ω i j, 0 ≤ V (Z ω i) j)
    (hVmax : ∀ ω i j, V (Z ω i) j ≤ Vmax j)
    (hβ : ∀ j, 0 ≤ β j) (j : Fin m) :
    P.E (fun ω =>
      let lamHat := onePassAlg G Finset.univ ((n : ℝ) + 1)
        (fun r : Fin n => S (Z ω r.castSucc)) (fun r : Fin n => V (Z ω r.castSucc))
        lamMin lamMax Vmax β
      lossAND G (fun r => S (Z ω r)) (fun r => V (Z ω r)) (Fin.last n) lamHat j) ≤ β j := by
  let F : (Fin (n + 1) → α) → Fin (n + 1) → ℝ := fun z i =>
    lossAND G (fun r => S (z r)) (fun r => V (z r)) i
      (onePassAlg G (Finset.univ.erase i) ((n : ℝ) + 1) (fun r => S (z r)) (fun r => V (z r))
        lamMin lamMax Vmax β) j
  have hlast_eq : ∀ ω,
      lossAND G (fun r => S (Z ω r)) (fun r => V (Z ω r)) (Fin.last n)
        (onePassAlg G Finset.univ ((n : ℝ) + 1)
          (fun r : Fin n => S (Z ω r.castSucc)) (fun r : Fin n => V (Z ω r.castSucc))
          lamMin lamMax Vmax β) j = F (Z ω) (Fin.last n) := by
    intro ω
    dsimp only [F]
    have hfun : onePassAlg G Finset.univ ((n : ℝ) + 1)
        (fun r : Fin n => S (Z ω r.castSucc)) (fun r : Fin n => V (Z ω r.castSucc))
        lamMin lamMax Vmax β =
        onePassAlg G (Finset.univ.erase (Fin.last n)) ((n : ℝ) + 1)
          (fun r => S (Z ω r)) (fun r => V (Z ω r)) lamMin lamMax Vmax β :=
      funext (onePassAlg_erase_last_eq_cal G (fun r => S (Z ω r)) (fun r =>
        V (Z ω r)) lamMin lamMax Vmax β)
    rw [hfun]
  have hswap : ∀ z i, F (fun r => z (Equiv.swap i (Fin.last n) r)) (Fin.last n) = F z i := by
    intro z i
    set σ := Equiv.swap i (Fin.last n)
    have hmap : (Finset.univ.erase (Fin.last n)).map σ.toEmbedding = Finset.univ.erase i := by
      ext x
      simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true,
        Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨r, hr, rfl⟩
        intro heq
        exact hr (σ.injective (by simpa [σ] using heq))
      · intro hne
        refine ⟨σ x, ?_, by simp [σ]⟩
        intro heq
        exact hne (by simpa [σ] using congrArg σ heq)
    have halg : onePassAlg G (Finset.univ.erase (Fin.last n)) ((n : ℝ) + 1)
        (fun r => S (z (σ r))) (fun r => V (z (σ r))) lamMin lamMax Vmax β =
        onePassAlg G (Finset.univ.erase i) ((n : ℝ) + 1)
          (fun r => S (z r)) (fun r => V (z r)) lamMin lamMax Vmax β :=
      funext fun u => onePassAlg_perm_inv G σ hmap ((n : ℝ) + 1)
        (S₁ := fun r => S (z (σ r))) (V₁ := fun r => V (z (σ r)))
        (S₂ := fun r => S (z r)) (V₂ := fun r => V (z r))
        (fun _ _ _ => rfl) (fun _ _ _ => rfl) lamMin lamMax Vmax β u
    dsimp only [F, lossAND]
    rw [halg]
    have hlast : σ (Fin.last n) = i := by simp [σ]
    have hreach : reachAND G (fun r => S (z (σ r))) (Fin.last n)
        (onePassAlg G (Finset.univ.erase i) ((n : ℝ) + 1) (fun r => S (z r)) (fun r => V (z r))
          lamMin lamMax Vmax β) j ↔
        reachAND G (fun r => S (z r)) i
        (onePassAlg G (Finset.univ.erase i) ((n : ℝ) + 1) (fun r => S (z r)) (fun r => V (z r))
          lamMin lamMax Vmax β) j := by
      unfold reachAND; simp only [hlast]
    simp only [hlast]
    exact lossOf_congr hreach _ _ _
  have hbm : ∀ i, IsBoundedMeasurable (fun ω => F (Z ω) i) := by
    intro i
    have hlam_meas : ∀ u, Measurable (fun ω =>
        onePassAlg G (Finset.univ.erase i) ((n : ℝ) + 1) (fun r => S (Z ω r)) (fun r => V (Z ω r))
          lamMin lamMax Vmax β u) :=
      fun u => onePassAlg_measurable G (Finset.univ.erase i) ((n : ℝ) + 1) hdom hSmeas hVmeas u
    have hact_meas : MeasurableSet {ω |
        reachAND G (fun r => S (Z ω r)) i
          (onePassAlg G (Finset.univ.erase i) ((n : ℝ) + 1) (fun r => S (Z ω r)) (fun r =>
            V (Z ω r))
            lamMin lamMax Vmax β) j ∧
        onePassAlg G (Finset.univ.erase i) ((n : ℝ) + 1) (fun r => S (Z ω r)) (fun r => V (Z ω r))
          lamMin lamMax Vmax β j < S (Z ω i) j} := by
      have hR : MeasurableSet {ω | reachAND G (fun r => S (Z ω r)) i
          (onePassAlg G (Finset.univ.erase i) ((n : ℝ) + 1) (fun r => S (Z ω r)) (fun r =>
            V (Z ω r))
            lamMin lamMax Vmax β) j} := by
        have hset : {ω | reachAND G (fun r => S (Z ω r)) i
            (onePassAlg G (Finset.univ.erase i) ((n : ℝ) + 1) (fun r => S (Z ω r)) (fun r =>
              V (Z ω r))
              lamMin lamMax Vmax β) j} =
            ⋂ u ∈ G.anc j, {ω | S (Z ω i) u ≤ onePassAlg G (Finset.univ.erase i) ((n : ℝ) + 1)
              (fun r => S (Z ω r)) (fun r => V (Z ω r)) lamMin lamMax Vmax β u} := by
          ext ω; simp [reachAND]
        rw [hset]
        exact Finset.measurableSet_biInter (G.anc j) fun u _ =>
          measurableSet_le_real (hSmeas i u) (hlam_meas u)
      exact hR.inter (measurableSet_lt_real (hlam_meas j) (hSmeas i j))
    refine ⟨?_, max 0 (Vmax j), fun ω => ?_⟩
    · dsimp only [F, lossAND, lossOf]
      let : DecidablePred (fun ω =>
          reachAND G (fun r => S (Z ω r)) i
            (onePassAlg G (Finset.univ.erase i) ((n : ℝ) + 1) (fun r => S (Z ω r)) (fun r =>
              V (Z ω r))
              lamMin lamMax Vmax β) j ∧
          onePassAlg G (Finset.univ.erase i) ((n : ℝ) + 1) (fun r => S (Z ω r)) (fun r => V (Z ω r))
            lamMin lamMax Vmax β j < S (Z ω i) j) := fun ω => Classical.propDecidable _
      exact measurable_ite_real hact_meas (hVmeas i j) measurable_const
    · have h0 : 0 ≤ F (Z ω) i := lossOf_nonneg (hV0 ω i j)
      have h1 : F (Z ω) i ≤ Vmax j := lossOf_le (hV0 ω i j) (hVmax ω i j)
      rw [abs_of_nonneg h0]
      exact le_trans h1 (le_max_right _ _)
  have havg_bm : IsBoundedMeasurable (fun ω => (∑ i : Fin (n + 1), F (Z ω) i) / ((n : ℝ) + 1)) := by
    have hsum := IsBoundedMeasurable.finset_sum Finset.univ fun i _ => hbm i
    have heq : (fun ω => (∑ i : Fin (n + 1), F (Z ω) i) / ((n : ℝ) + 1)) =
        fun ω => (((n : ℝ) + 1)⁻¹) * ∑ i : Fin (n + 1), F (Z ω) i := by ext ω; ring
    rw [heq]; exact hsum.smul _
  have heq_fun : (fun ω =>
      lossAND G (fun r => S (Z ω r)) (fun r => V (Z ω r)) (Fin.last n)
        (onePassAlg G Finset.univ ((n : ℝ) + 1)
          (fun r : Fin n => S (Z ω r.castSucc)) (fun r : Fin n => V (Z ω r.castSucc))
          lamMin lamMax Vmax β) j) = fun ω => F (Z ω) (Fin.last n) := funext hlast_eq
  rw [heq_fun, exchangeable_expect_eq_loo_avg hExch F hswap hbm, ← P.E_const (β j)]
  exact P.E_mono havg_bm (IsBoundedMeasurable.const (β j)) fun ω =>
    onePass_loo_risk_le G hdom (hSmax ω) (hV0 ω) (hVmax ω) hβ j

/-- **Theorem Exch-A2 (`onePass_expected_risk_ge`)**: Exchangeability lift of `OnePass` tie-free
    `O(1/n)` tightness lower bound! -/
theorem onePass_expected_risk_ge {Ω α : Type*} [MeasurableSpace Ω] {m n : ℕ} (G : DAG m)
    (P : ProbSpace Ω) (Z : Ω → Fin (n + 1) → α) (hExch : IsExchangeable P Z)
    (S V : α → Fin m → ℝ) (lamMin lamMax Vmin Vmax β : Fin m → ℝ) {R : ℝ}
    (hSmeas : ∀ i j, Measurable (fun ω => S (Z ω i) j))
    (hVmeas : ∀ i j, Measurable (fun ω => V (Z ω i) j))
    (hdom : ∀ j, lamMin j ≤ lamMax j)
    (hSmin : ∀ ω i j, lamMin j < S (Z ω i) j) (hSmax : ∀ ω i j, S (Z ω i) j ≤ lamMax j)
    (hVmin_pos : ∀ j, 0 < Vmin j) (hVmin : ∀ ω i j, Vmin j ≤ V (Z ω i) j)
    (hVmax : ∀ ω i j, V (Z ω i) j ≤ Vmax j) (hβ : ∀ j, 0 ≤ β j)
    (hinj : ∀ ω j, Function.Injective (fun i => S (Z ω i) j))
    (hbud : ∀ j, β j / Vmin j + ∑ u ∈ G.anc j, β u / Vmin u < 1)
    (hR : ∀ u, Vmax u / Vmin u ≤ R) (hR0 : 0 ≤ R) (j : Fin m) :
    β j - 2 * Vmax j * (1 + R * (G.ancLayerWidth j : ℝ)) ^ G.depth j / ((n : ℝ) + 1) ≤
      P.E (fun ω =>
        let lamHat := onePassAlg G Finset.univ ((n : ℝ) + 1)
          (fun r : Fin n => S (Z ω r.castSucc)) (fun r : Fin n => V (Z ω r.castSucc))
          lamMin lamMax Vmax β
        lossAND G (fun r => S (Z ω r)) (fun r => V (Z ω r)) (Fin.last n) lamHat j) := by
  have hV0 : ∀ ω i j, 0 ≤ V (Z ω i) j :=
    fun ω i j => le_trans (le_of_lt (hVmin_pos j)) (hVmin ω i j)
  let F : (Fin (n + 1) → α) → Fin (n + 1) → ℝ := fun z i =>
    lossAND G (fun r => S (z r)) (fun r => V (z r)) i
      (onePassAlg G (Finset.univ.erase i) ((n : ℝ) + 1) (fun r => S (z r)) (fun r => V (z r))
        lamMin lamMax Vmax β) j
  have hlast_eq : ∀ ω,
      lossAND G (fun r => S (Z ω r)) (fun r => V (Z ω r)) (Fin.last n)
        (onePassAlg G Finset.univ ((n : ℝ) + 1)
          (fun r : Fin n => S (Z ω r.castSucc)) (fun r : Fin n => V (Z ω r.castSucc))
          lamMin lamMax Vmax β) j = F (Z ω) (Fin.last n) := fun ω => by
    dsimp only [F]
    rw [funext (onePassAlg_erase_last_eq_cal G (fun r => S (Z ω r)) (fun r =>
      V (Z ω r)) lamMin lamMax Vmax β)]
  have hswap : ∀ z i, F (fun r => z (Equiv.swap i (Fin.last n) r)) (Fin.last n) = F z i := by
    intro z i; set σ := Equiv.swap i (Fin.last n)
    have hmap : (Finset.univ.erase (Fin.last n)).map σ.toEmbedding = Finset.univ.erase i := by
      ext x
      simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true,
        Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨r, hr, rfl⟩ heq; exact hr (σ.injective (by simpa [σ] using heq))
      · intro hne; refine ⟨σ x, fun heq => hne (by simpa [σ] using congrArg σ heq), by simp [σ]⟩
    have halg : onePassAlg G (Finset.univ.erase (Fin.last n)) ((n : ℝ) + 1)
        (fun r => S (z (σ r))) (fun r => V (z (σ r))) lamMin lamMax Vmax β =
        onePassAlg G (Finset.univ.erase i) ((n : ℝ) + 1)
          (fun r => S (z r)) (fun r => V (z r)) lamMin lamMax Vmax β :=
      funext fun u => onePassAlg_perm_inv G σ hmap ((n : ℝ) + 1)
        (S₁ := fun r => S (z (σ r))) (V₁ := fun r => V (z (σ r)))
        (S₂ := fun r => S (z r)) (V₂ := fun r => V (z r))
        (fun _ _ _ => rfl) (fun _ _ _ => rfl) lamMin lamMax Vmax β u
    dsimp only [F, lossAND]; rw [halg]
    have hlast : σ (Fin.last n) = i := by simp [σ]
    simp only [hlast]
    exact lossOf_congr (by unfold reachAND; simp only [hlast]) _ _ _
  have hbm : ∀ i, IsBoundedMeasurable (fun ω => F (Z ω) i) := by
    intro i
    have hlam_meas : ∀ u, Measurable (fun ω =>
        onePassAlg G (Finset.univ.erase i) ((n : ℝ) + 1) (fun r => S (Z ω r)) (fun r => V (Z ω r))
          lamMin lamMax Vmax β u) :=
      fun u => onePassAlg_measurable G (Finset.univ.erase i) ((n : ℝ) + 1) hdom hSmeas hVmeas u
    have hR : MeasurableSet {ω | reachAND G (fun r => S (Z ω r)) i
        (onePassAlg G (Finset.univ.erase i) ((n : ℝ) + 1) (fun r => S (Z ω r)) (fun r => V (Z ω r))
          lamMin lamMax Vmax β) j} := by
      have hset : {ω | reachAND G (fun r => S (Z ω r)) i
          (onePassAlg G (Finset.univ.erase i) ((n : ℝ) + 1) (fun r => S (Z ω r)) (fun r =>
            V (Z ω r))
            lamMin lamMax Vmax β) j} =
          ⋂ u ∈ G.anc j, {ω | S (Z ω i) u ≤ onePassAlg G (Finset.univ.erase i) ((n : ℝ) + 1)
            (fun r => S (Z ω r)) (fun r => V (Z ω r)) lamMin lamMax Vmax β u} := by
        ext ω; simp [reachAND]
      rw [hset]
      exact Finset.measurableSet_biInter (G.anc j) fun u _ =>
        measurableSet_le_real (hSmeas i u) (hlam_meas u)
    refine ⟨?_, max 0 (Vmax j), fun ω => ?_⟩
    · dsimp only [F, lossAND, lossOf]
      let : DecidablePred (fun ω =>
          reachAND G (fun r => S (Z ω r)) i
            (onePassAlg G (Finset.univ.erase i) ((n : ℝ) + 1) (fun r => S (Z ω r)) (fun r =>
              V (Z ω r))
              lamMin lamMax Vmax β) j ∧
          onePassAlg G (Finset.univ.erase i) ((n : ℝ) + 1) (fun r => S (Z ω r)) (fun r => V (Z ω r))
            lamMin lamMax Vmax β j < S (Z ω i) j) := fun ω => Classical.propDecidable _
      exact measurable_ite_real (hR.inter (measurableSet_lt_real (hlam_meas j) (hSmeas i j)))
        (hVmeas i j) measurable_const
    · dsimp only [F, lossAND]
      rw [abs_of_nonneg (lossOf_nonneg (hV0 ω i j))]
      exact le_trans (lossOf_le (hV0 ω i j) (hVmax ω i j)) (le_max_right _ _)
  have havg_bm : IsBoundedMeasurable (fun ω => (∑ i : Fin (n + 1), F (Z ω) i) / ((n : ℝ) + 1)) := by
    have hsum := IsBoundedMeasurable.finset_sum Finset.univ fun i _ => hbm i
    have heq : (fun ω => (∑ i : Fin (n + 1), F (Z ω) i) / ((n : ℝ) + 1)) =
        fun ω => (((n : ℝ) + 1)⁻¹) * ∑ i : Fin (n + 1), F (Z ω) i := by ext ω; ring
    rw [heq]; exact hsum.smul _
  have heq_fun : (fun ω =>
      lossAND G (fun r => S (Z ω r)) (fun r => V (Z ω r)) (Fin.last n)
        (onePassAlg G Finset.univ ((n : ℝ) + 1)
          (fun r : Fin n => S (Z ω r.castSucc)) (fun r : Fin n => V (Z ω r.castSucc))
          lamMin lamMax Vmax β) j) = fun ω => F (Z ω) (Fin.last n) := funext hlast_eq
  rw [heq_fun, exchangeable_expect_eq_loo_avg hExch F hswap hbm]
  rw [← P.E_const (β j -
    2 * Vmax j * (1 + R * (G.ancLayerWidth j : ℝ)) ^ G.depth j / ((n : ℝ) + 1))]
  exact P.E_mono (IsBoundedMeasurable.const _) havg_bm fun ω =>
    le_of_lt
      (onePass_loo_risk_gt G hdom (hSmin ω) (hSmax ω) hVmin_pos (hVmin ω) (hVmax ω) hβ (hinj ω)
      hbud hR hR0 j)

/-- Measurability of `signedEvenAlg` whenever the activation preserves measurability of
thresholds. -/
lemma signedEvenAlg_measurable {Ω α : Type*} [MeasurableSpace Ω] {m : ℕ} (G : DAG m)
    {ι : Type*} [Finite ι] (I : Finset ι) (N : ℝ)
    (S V : α → Fin m → ℝ) (A : SampleBimonotoneActivation G α)
    (Z : Ω → ι → α) {lamMin lamMax Vmax β : Fin m → ℝ}
    (hdom : ∀ j, lamMin j ≤ lamMax j)
    (hS : ∀ r j, Measurable (fun ω => S (Z ω r) j))
    (hV : ∀ r j, Measurable (fun ω => V (Z ω r) j))
    (hAmeas : ∀ (j : Fin m) (r : ι) (lamP lamM : Ω → Fin m → ℝ),
      (∀ u ∈ G.anc j, Measurable (fun ω => lamP ω u) ∧ Measurable (fun ω => lamM ω u)) →
      MeasurableSet {ω | A.act j (Z ω r) (lamP ω) (lamM ω)}) (j : Fin m) :
    ∀ k : ℤ, Measurable (fun ω =>
      signedEvenAlg G I N (fun r => S (Z ω r)) (fun r => V (Z ω r)) (A.onTuple (Z ω))
        lamMin lamMax Vmax β j k) := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    intro k
    have heq : (fun ω => signedEvenAlg G I N (fun r => S (Z ω r)) (fun r => V (Z ω r))
          (A.onTuple (Z ω)) lamMin lamMax Vmax β j k) =
        fun ω => genInv I (fun r => S (Z ω r) j)
          (fun r => iteZero (A.act j (Z ω r)
            (fun u => signedEvenAlg G I N (fun r => S (Z ω r)) (fun r => V (Z ω r))
              (A.onTuple (Z ω)) lamMin lamMax Vmax β u (k + 1))
            (fun u => signedEvenAlg G I N (fun r => S (Z ω r)) (fun r => V (Z ω r))
              (A.onTuple (Z ω)) lamMin lamMax Vmax β u (1 - k)))
            (V (Z ω r) j / N))
          0 (lamMin j) (lamMax j) (β j - (k : ℝ) * (Vmax j / N)) := by
      ext ω; exact signedEvenAlg_eq G I N _ _ _ lamMin lamMax Vmax β j k
    rw [heq]
    refine genInv_measurable I _ _ _ _ (hdom j) (fun r => hS r j) (fun r => ?_)
    have hact_m :=
      hAmeas j r _ _ fun u hu => ⟨ih u (G.anc_lt hu) (k + 1), ih u (G.anc_lt hu) (1 - k)⟩
    have hdiv : Measurable (fun ω => V (Z ω r) j / N) := by
      simpa [div_eq_mul_inv, mul_comm] using measurable_const_mul_real N⁻¹ (hV r j)
    unfold iteZero
    let : DecidablePred (fun ω => A.act j (Z ω r)
        (fun u => signedEvenAlg G I N (fun r => S (Z ω r)) (fun r => V (Z ω r))
          (A.onTuple (Z ω)) lamMin lamMax Vmax β u (k + 1))
        (fun u => signedEvenAlg G I N (fun r => S (Z ω r)) (fun r => V (Z ω r))
          (A.onTuple (Z ω)) lamMin lamMax Vmax β u (1 - k))) := fun ω => Classical.propDecidable _
    exact measurable_ite_real hact_m hdiv measurable_const

/-- **Theorem Exch-D (`signed_expected_risk_le`)**: Exact finite-sample distribution-free expected
    risk control `E[V_j * 1{E_j(λ̂(Z_{1:n}))}] ≤ β_j` for `Signed-DAG-MultiRisk` on ALL
    bimonotone / signed / arbitrary Boolean DAGs (Classes I-IV) under ANY exchangeable law `P`!
    (Specializing to `A.toSampleBimonotone` immediately gives `multiLevel_expected_risk_le`!) -/
theorem signed_expected_risk_le {Ω α : Type*} [MeasurableSpace Ω] {m n : ℕ} (G : DAG m)
    (P : ProbSpace Ω) (Z : Ω → Fin (n + 1) → α) (hExch : IsExchangeable P Z)
    (S V : α → Fin m → ℝ) (A : SampleBimonotoneActivation G α)
    (lamMin lamMax Vmax β : Fin m → ℝ)
    (hSmeas : ∀ i j, Measurable (fun ω => S (Z ω i) j))
    (hVmeas : ∀ i j, Measurable (fun ω => V (Z ω i) j))
    (hAmeas : ∀ (j : Fin m) (r : Fin (n + 1)) (lamP lamM : Ω → Fin m → ℝ),
      (∀ u ∈ G.anc j, Measurable (fun ω => lamP ω u) ∧ Measurable (fun ω => lamM ω u)) →
      MeasurableSet {ω | A.act j (Z ω r) (lamP ω) (lamM ω)})
    (hdom : ∀ j, lamMin j ≤ lamMax j)
    (hSmax : ∀ ω i j, S (Z ω i) j ≤ lamMax j)
    (hV0 : ∀ ω i j, 0 ≤ V (Z ω i) j)
    (hVmax : ∀ ω i j, V (Z ω i) j ≤ Vmax j)
    (hβ : ∀ j, 0 ≤ β j) (j : Fin m) :
    P.E (fun ω =>
      let lamHat := fun u => signedEvenAlg G Finset.univ ((n : ℝ) + 1)
        (fun r : Fin n => S (Z ω r.castSucc)) (fun r : Fin n => V (Z ω r.castSucc))
        (A.onTuple (fun r : Fin n => Z ω r.castSucc)) lamMin lamMax Vmax β u 1
      lossOf (A.act j (Z ω (Fin.last n)) lamHat lamHat) (S (Z ω (Fin.last n)) j) (lamHat j)
        (V (Z ω (Fin.last n)) j)) ≤ β j := by
  let F : (Fin (n + 1) → α) → Fin (n + 1) → ℝ := fun z i =>
    let lamHat := fun u => signedEvenAlg G (Finset.univ.erase i) ((n : ℝ) + 1)
      (fun r => S (z r)) (fun r => V (z r)) (A.onTuple z) lamMin lamMax Vmax β u 1
    lossOf (A.act j (z i) lamHat lamHat) (S (z i) j) (lamHat j) (V (z i) j)
  have hlast_eq : ∀ ω,
      (let lamHat := fun u => signedEvenAlg G Finset.univ ((n : ℝ) + 1)
          (fun r : Fin n => S (Z ω r.castSucc)) (fun r : Fin n => V (Z ω r.castSucc))
          (A.onTuple (fun r : Fin n => Z ω r.castSucc)) lamMin lamMax Vmax β u 1;
        lossOf (A.act j (Z ω (Fin.last n)) lamHat lamHat) (S (Z ω (Fin.last n)) j) (lamHat j)
          (V (Z ω (Fin.last n)) j)) = F (Z ω) (Fin.last n) := by
    intro ω
    have hfun : (fun u => signedEvenAlg G Finset.univ ((n : ℝ) + 1)
        (fun r : Fin n => S (Z ω r.castSucc)) (fun r : Fin n => V (Z ω r.castSucc))
        (A.onTuple (fun r : Fin n => Z ω r.castSucc)) lamMin lamMax Vmax β u 1) =
        fun u => signedEvenAlg G (Finset.univ.erase (Fin.last n)) ((n : ℝ) + 1)
          (fun r => S (Z ω r)) (fun r => V (Z ω r)) (A.onTuple (Z ω)) lamMin lamMax Vmax β u 1 :=
      funext fun u => signedEvenAlg_erase_last_eq_cal G S V A (Z ω) lamMin lamMax Vmax β u 1
    dsimp only [F]
    have hpt := congrFun hfun j
    simp only [hfun, hpt]
  have hswap : ∀ z i, F (fun r => z (Equiv.swap i (Fin.last n) r)) (Fin.last n) = F z i := by
    intro z i; set σ := Equiv.swap i (Fin.last n)
    have hmap : (Finset.univ.erase (Fin.last n)).map σ.toEmbedding = Finset.univ.erase i := by
      ext x
      simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true,
        Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨r, hr, rfl⟩ heq; exact hr (σ.injective (by simpa [σ] using heq))
      · intro hne; refine ⟨σ x, fun heq => hne (by simpa [σ] using congrArg σ heq), by simp [σ]⟩
    have halg : (fun u => signedEvenAlg G (Finset.univ.erase (Fin.last n)) ((n : ℝ) + 1)
        (fun r => S (z (σ r))) (fun r => V (z (σ r))) (A.onTuple (fun r => z (σ r)))
        lamMin lamMax Vmax β u 1) =
        fun u => signedEvenAlg G (Finset.univ.erase i) ((n : ℝ) + 1)
          (fun r => S (z r)) (fun r => V (z r)) (A.onTuple z) lamMin lamMax Vmax β u 1 :=
      funext fun u => signedEvenAlg_perm_inv G σ hmap ((n : ℝ) + 1) S V A (fun _ _ => rfl)
        lamMin lamMax Vmax β u 1
    dsimp only [F]
    have hlast : σ (Fin.last n) = i := by simp [σ]
    have halg_j := congrFun halg j
    simp only [halg, halg_j, hlast]
  have hbm : ∀ i, IsBoundedMeasurable (fun ω => F (Z ω) i) := by
    intro i
    have hlam_meas : ∀ u, Measurable (fun ω =>
        signedEvenAlg G (Finset.univ.erase i) ((n : ℝ) + 1)
          (fun r => S (Z ω r)) (fun r => V (Z ω r)) (A.onTuple (Z ω)) lamMin lamMax Vmax β u 1) :=
      fun u => signedEvenAlg_measurable G (Finset.univ.erase i) ((n : ℝ) +
        1) S V A Z hdom hSmeas hVmeas hAmeas u 1
    have hact_m := hAmeas j i _ _ fun u _ => ⟨hlam_meas u, hlam_meas u⟩
    refine ⟨?_, max 0 (Vmax j), fun ω => ?_⟩
    · dsimp only [F, lossOf]
      let : DecidablePred (fun ω =>
          A.act j (Z ω i)
            (fun u => signedEvenAlg G (Finset.univ.erase i) ((n : ℝ) + 1)
              (fun r => S (Z ω r)) (fun r => V (Z ω r)) (A.onTuple (Z ω)) lamMin lamMax Vmax β u 1)
            (fun u => signedEvenAlg G (Finset.univ.erase i) ((n : ℝ) + 1)
              (fun r => S (Z ω r)) (fun r =>
                V (Z ω r)) (A.onTuple (Z ω)) lamMin lamMax Vmax β u 1) ∧
          signedEvenAlg G (Finset.univ.erase i) ((n : ℝ) + 1)
            (fun r => S (Z ω r)) (fun r => V (Z ω r)) (A.onTuple (Z ω)) lamMin lamMax Vmax β j 1 <
          S (Z ω i) j) := fun ω => Classical.propDecidable _
      exact measurable_ite_real (hact_m.inter (measurableSet_lt_real (hlam_meas j) (hSmeas i j)))
        (hVmeas i j) measurable_const
    · rw [abs_of_nonneg (lossOf_nonneg (hV0 ω i j))]
      exact le_trans (lossOf_le (hV0 ω i j) (hVmax ω i j)) (le_max_right _ _)
  have havg_bm : IsBoundedMeasurable (fun ω => (∑ i : Fin (n + 1), F (Z ω) i) / ((n : ℝ) + 1)) := by
    have hsum := IsBoundedMeasurable.finset_sum Finset.univ fun i _ => hbm i
    have heq : (fun ω => (∑ i : Fin (n + 1), F (Z ω) i) / ((n : ℝ) + 1)) =
        fun ω => (((n : ℝ) + 1)⁻¹) * ∑ i : Fin (n + 1), F (Z ω) i := by ext ω; ring
    rw [heq]; exact hsum.smul _
  rw [funext hlast_eq, exchangeable_expect_eq_loo_avg hExch F hswap hbm, ← P.E_const (β j)]
  exact P.E_mono havg_bm (IsBoundedMeasurable.const (β j)) fun ω =>
    signed_loo_risk_le G (A.onTuple (Z ω)) hdom (hSmax ω) (hV0 ω) (hVmax ω) hβ j

/-- **Theorem Exch-B1 (`multiLevel_expected_risk_le`)**: Direct specialization of
`signed_expected_risk_le`
    to ALL monotone parent-gated DAGs (Classes I-III, `≤ m(D + 1)` thresholds). -/
theorem multiLevel_expected_risk_le {Ω α : Type*} [MeasurableSpace Ω] {m n : ℕ} (G : DAG m)
    (P : ProbSpace Ω) (Z : Ω → Fin (n + 1) → α) (hExch : IsExchangeable P Z)
    (S V : α → Fin m → ℝ) (A : SampleMonotoneActivation G α)
    (lamMin lamMax Vmax β : Fin m → ℝ)
    (hSmeas : ∀ i j, Measurable (fun ω => S (Z ω i) j))
    (hVmeas : ∀ i j, Measurable (fun ω => V (Z ω i) j))
    (hAmeas : ∀ (j : Fin m) (r : Fin (n + 1)) (lam : Ω → Fin m → ℝ),
      (∀ u ∈ G.anc j, Measurable (fun ω => lam ω u)) →
      MeasurableSet {ω | A.act j (Z ω r) (lam ω)})
    (hdom : ∀ j, lamMin j ≤ lamMax j)
    (hSmax : ∀ ω i j, S (Z ω i) j ≤ lamMax j)
    (hV0 : ∀ ω i j, 0 ≤ V (Z ω i) j)
    (hVmax : ∀ ω i j, V (Z ω i) j ≤ Vmax j)
    (hβ : ∀ j, 0 ≤ β j) (j : Fin m) :
    P.E (fun ω =>
      let lamHat := fun u => multiLevelAlg G Finset.univ ((n : ℝ) + 1)
        (fun r : Fin n => S (Z ω r.castSucc)) (fun r : Fin n => V (Z ω r.castSucc))
        (A.onTuple (fun r : Fin n => Z ω r.castSucc)) lamMin lamMax Vmax β u 1
      lossOf (A.act j (Z ω (Fin.last n)) lamHat) (S (Z ω (Fin.last n)) j) (lamHat j)
        (V (Z ω (Fin.last n)) j)) ≤ β j :=
  signed_expected_risk_le G P Z hExch S V A.toSampleBimonotone lamMin lamMax Vmax β
    hSmeas hVmeas (fun j r lamP _ h => hAmeas j r lamP fun u hu => (h u hu).1)
    hdom hSmax hV0 hVmax hβ j


end ExchangeabilityWrapper
end SolveAll.GraphStructuredMultipleRiskControl

end

end Papers.multirisk_dag
