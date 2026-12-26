module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "General-Rank Intrinsic Cramér–Rao Lower Bounds and Curvature Geometry on Tucker
Manifolds",
Hexagon 2612.01057v1 (30 November 2026), https://hexagonmath.org/2612.01057v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/tucker-crlb-lean/tree/d0de2c50a5c798576f5e88943bd70189560ae060
-/

public import Papers.tucker_crlb.Part06

/-!
# General-Rank Intrinsic Cramér–Rao Lower Bounds and Curvature Geometry on Tucker Manifolds (Part
7)

Part 7 of 13 of the Lean 4 formalization of Hexagon `2612.01057v1`.
-/

namespace Papers.tucker_crlb

@[expose] public section

open scoped BigOperators Matrix ENNReal
open Finset Filter Topology
namespace SolveAll.TuckerManifoldIntrinsicCRLB
section DaniellLebesgue

/-- Upper-semicontinuous compactly-supported lower approximation of any step function `L`. -/
lemma exists_usc_lower_approx {n : ℕ} (L : List (ℝ × Box n)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (L_sub : List (ℝ × Box n)) (g_usc : (Fin n → ℝ) → ℝ) (R : ℝ),
      0 < R ∧
      (∀ y, evalStep L_sub y ≤ g_usc y) ∧
      (∀ y, g_usc y ≤ evalStep L y) ∧
      stepInt L - ε ≤ stepInt L_sub ∧
      (∀ y₀, ∃ U : Set (Fin n → ℝ), IsOpen U ∧ y₀ ∈ U ∧ ∀ y ∈ U, g_usc y ≤ g_usc y₀) ∧
      (∀ y, (∃ t, R < |y t|) → evalStep L_sub y = 0) := by
  induction L generalizing ε with
  | nil =>
      exact ⟨[], fun _ => 0, 1, one_pos, fun _ => le_rfl, fun _ => le_rfl,
        by simp [stepInt]; linarith,
        fun _ => ⟨Set.univ, isOpen_univ, trivial, fun _ _ => le_rfl⟩,
        fun _ _ => rfl⟩
  | cons p L ih =>
      obtain ⟨L'_sub, g'_usc, R', hR'_pos, hle1', hle2', hint', husc', hsupp'⟩ :=
        ih (half_pos hε)
      rcases p with ⟨a, P⟩
      -- Construct approximation for the single term (a, P) with tolerance ε/2
      have hsingle : ∃ (L₁ : List (ℝ × Box n)) (g₁ : (Fin n → ℝ) → ℝ) (R₁ : ℝ),
          0 < R₁ ∧
          (∀ y, evalStep L₁ y ≤ g₁ y) ∧
          (∀ y, g₁ y ≤ a * boxInd P y) ∧
          a * boxVol P - ε / 2 ≤ stepInt L₁ ∧
          (∀ y₀, ∃ U : Set (Fin n → ℝ), IsOpen U ∧ y₀ ∈ U ∧ ∀ y ∈ U, g₁ y ≤ g₁ y₀) ∧
          (∀ y, (∃ t, R₁ < |y t|) → evalStep L₁ y = 0) := by
        by_cases ha0 : a = 0
        · subst ha0
          exact ⟨[], fun _ => 0, 1, one_pos, fun _ => le_rfl, fun _ => by simp,
            by simp [stepInt]; linarith,
            fun _ => ⟨Set.univ, isOpen_univ, trivial, fun _ _ => le_rfl⟩,
            fun _ _ => rfl⟩
        · by_cases hapos : 0 < a
          · by_cases hstrict : ∀ t, P.lo t < P.hi t
            · obtain ⟨η, hη_pos, hη_lt, hη_vol⟩ :=
                exists_shrink_boxVol_ge P hstrict (div_pos (half_pos hε) hapos)
              let P_in : Box n := ⟨fun t => P.lo t + η, fun t => P.hi t - η, fun t => (hη_lt t).le⟩
              let F : Set (Fin n → ℝ) := { y | ∀ t, P.lo t + η ≤ y t ∧ y t ≤ P.hi t - η }
              have hF_closed : IsClosed F := by
                have hEq : F = ⋂ t : Fin n,
                  (fun y : Fin n → ℝ => y t) ⁻¹' Set.Icc (P.lo t + η) (P.hi t - η) := by
                  ext y; simp [F]
                rw [hEq]
                exact isClosed_iInter fun t => isClosed_Icc.preimage (continuous_apply t)
              let g₁ : (Fin n → ℝ) → ℝ := fun y => if y ∈ F then a else 0
              let R₁ : ℝ := 1 + ∑ t : Fin n, (|P.lo t| + |P.hi t| + η)
              have hR₁_pos : 0 < R₁ := by
                have hsum_nn : 0 ≤ ∑ t : Fin n, (|P.lo t| + |P.hi t| + η) :=
                  Finset.sum_nonneg fun t _ =>
                    by linarith [abs_nonneg (P.lo t), abs_nonneg (P.hi t)]
                linarith
              refine ⟨[(a, P_in)], g₁, R₁, hR₁_pos, ?_, ?_, ?_, ?_, ?_⟩
              · intro y
                simp only [evalStep, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                  add_zero, g₁]
                by_cases hy : y ∈ F
                · rw [ite_eq_left hy]
                  exact mul_le_of_le_one_right hapos.le (boxInd_le_one P_in y)
                · rw [ite_eq_right hy]
                  have h0 : boxInd P_in y = 0 := by
                    simp only [F, Set.mem_ofPred_eq, not_forall] at hy
                    obtain ⟨t, ht⟩ := hy
                    refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
                    simp only [box1, P_in]
                    rw [ite_eq_right (by rintro ⟨h1, h2⟩; exact ht ⟨h1, h2.le⟩)]
                  rw [h0, mul_zero]
              · intro y
                simp only [g₁]
                by_cases hy : y ∈ F
                · rw [ite_eq_left hy]
                  have h1 : boxInd P y = 1 := by
                    refine Finset.prod_eq_one fun t _ => ?_
                    simp only [box1]
                    have ht := hy t
                    rw [ite_eq_left ⟨by linarith, by linarith⟩]
                  rw [h1, mul_one]
                · rw [ite_eq_right hy]
                  exact mul_nonneg hapos.le (boxInd_nonneg P y)
              · simp only [stepInt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                  add_zero,
                  boxVol, P_in]
                have hmul := mul_le_mul_of_nonneg_left hη_vol hapos.le
                have hcancel : a * (boxVol P - ε / 2 / a) = a * boxVol P - ε / 2 := by
                  field_simp [hapos.ne']
                simp only [boxVol] at hmul hcancel
                linarith
              · intro y₀
                by_cases hy₀ : y₀ ∈ F
                · refine ⟨Set.univ, isOpen_univ, trivial, fun y _ => ?_⟩
                  simp only [g₁, ite_eq_left hy₀]
                  split_ifs <;> linarith
                · refine ⟨Fᶜ, hF_closed.isOpen_compl, hy₀, fun y hy => ?_⟩
                  simp only [g₁, ite_eq_right hy₀, ite_eq_right hy, le_rfl]
              · intro y ⟨t, ht⟩
                simp only [evalStep, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                  add_zero]
                have h0 : boxInd P_in y = 0 := by
                  refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
                  simp only [box1, P_in]
                  have hleR : |P.lo t| + |P.hi t| + η ≤ R₁ := by
                    have hmem : |P.lo t| + |P.hi t| + η ≤ ∑ s : Fin n, (|P.lo s| + |P.hi s| + η) :=
                      Finset.single_le_sum (f := fun s : Fin n => |P.lo s| + |P.hi s| + η)
                        (fun s _ => by linarith [abs_nonneg (P.lo s), abs_nonneg (P.hi s)])
                        (Finset.mem_univ t)
                    dsimp only [R₁]; linarith
                  rw [ite_eq_right]
                  rintro ⟨h1, h2⟩
                  have habs : |y t| ≤ |P.lo t| + |P.hi t| + η := by
                    rw [abs_le]
                    constructor
                    · linarith [neg_abs_le (P.lo t), abs_nonneg (P.hi t)]
                    · linarith [le_abs_self (P.hi t), abs_nonneg (P.lo t)]
                  linarith
                rw [h0, mul_zero]
            · -- Degenerate box: ∃ t, P.lo t = P.hi t
              push Not at hstrict
              obtain ⟨t₀, ht₀⟩ := hstrict
              have heq : P.lo t₀ = P.hi t₀ := le_antisymm (P.le t₀) ht₀
              have hvol0 : boxVol P = 0 :=
                Finset.prod_eq_zero (Finset.mem_univ t₀) (by linarith)
              have hind0 : ∀ y, boxInd P y = 0 := fun y =>
                Finset.prod_eq_zero (Finset.mem_univ t₀) (by
                  simp only [box1]
                  exact ite_eq_right (by rintro ⟨h1, h2⟩; linarith))
              exact ⟨[], fun _ => 0, 1, one_pos, fun _ => le_rfl, fun y =>
                by rw [hind0 y, mul_zero],
                by rw [hvol0, mul_zero]; simp [stepInt]; linarith,
                fun _ => ⟨Set.univ, isOpen_univ, trivial, fun _ _ => le_rfl⟩,
                fun _ _ => rfl⟩
          · -- Negative coefficient a < 0
            have haneg : a < 0 := lt_of_le_of_ne (not_lt.mp hapos) ha0
            have hna : 0 < -a := by linarith
            obtain ⟨η2, hη2_pos, hη2_vol⟩ := exists_enlarge_boxVol_le P (div_pos (half_pos hε) hna)
            let η := η2 / 2
            have hη_pos : 0 < η := half_pos hη2_pos
            let P_out : Box n :=
              ⟨fun t => P.lo t - η, fun t => P.hi t + η, fun t => by linarith [P.le t]⟩
            let O : Set (Fin n → ℝ) := { y | ∀ t, P.lo t - η < y t ∧ y t < P.hi t + η }
            have hO_open : IsOpen O := by
              have hEq : O = ⋂ t : Fin n,
                (fun y : Fin n → ℝ => y t) ⁻¹' Set.Ioo (P.lo t - η) (P.hi t + η) := by
                ext y; simp [O]
              rw [hEq]
              exact isOpen_iInter_of_finite fun t => isOpen_Ioo.preimage (continuous_apply t)
            let g₁ : (Fin n → ℝ) → ℝ := fun y => if y ∈ O then a else 0
            let R₁ : ℝ := 1 + ∑ t : Fin n, (|P.lo t| + |P.hi t| + η)
            have hR₁_pos : 0 < R₁ := by
              have hsum_nn : 0 ≤ ∑ t : Fin n, (|P.lo t| + |P.hi t| + η) :=
                Finset.sum_nonneg fun t _ => by linarith [abs_nonneg (P.lo t), abs_nonneg (P.hi t)]
              linarith
            refine ⟨[(a, P_out)], g₁, R₁, hR₁_pos, ?_, ?_, ?_, ?_, ?_⟩
            · intro y
              simp only [evalStep, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                add_zero, g₁]
              by_cases hy : y ∈ O
              · rw [ite_eq_left hy]
                have h1 : boxInd P_out y = 1 := by
                  refine Finset.prod_eq_one fun t _ => ?_
                  simp only [box1, P_out]
                  rw [ite_eq_left ⟨(hy t).1.le, (hy t).2⟩]
                rw [h1, mul_one]
              · rw [ite_eq_right hy]
                exact mul_nonpos_of_nonpos_of_nonneg haneg.le (boxInd_nonneg P_out y)
            · intro y
              simp only [g₁]
              by_cases hy : y ∈ O
              · rw [ite_eq_left hy]
                have hle1 := boxInd_le_one P y
                nlinarith
              · rw [ite_eq_right hy]
                have h0 : boxInd P y = 0 := by
                  simp only [O, Set.mem_ofPred_eq, not_forall] at hy
                  obtain ⟨t, ht⟩ := hy
                  refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
                  simp only [box1]
                  rw [ite_eq_right (by rintro ⟨h1, h2⟩; exact ht ⟨by linarith, by linarith⟩)]
                rw [h0, mul_zero]
            · simp only [stepInt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                add_zero]
              have hbv : boxVol P_out = ∏ t : Fin n, (P.hi t - P.lo t + η2) := by
                simp only [boxVol, P_out]
                exact Finset.prod_congr rfl fun t _ => by dsimp only [η]; ring
              rw [hbv]
              have hmul := mul_le_mul_of_nonneg_left hη2_vol hna.le
              have hcancel : -a * (boxVol P + ε / 2 / -a) = -a * boxVol P + ε / 2 := by
                field_simp [hna.ne']; ring
              linarith
            · intro y₀
              by_cases hy₀ : y₀ ∈ O
              · refine ⟨O, hO_open, hy₀, fun y hy => ?_⟩
                simp only [g₁, ite_eq_left hy₀, ite_eq_left hy, le_rfl]
              · refine ⟨Set.univ, isOpen_univ, trivial, fun y _ => ?_⟩
                simp only [g₁, ite_eq_right hy₀]
                split_ifs <;> linarith
            · intro y ⟨t, ht⟩
              simp only [evalStep, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                add_zero]
              have h0 : boxInd P_out y = 0 := by
                refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
                simp only [box1, P_out]
                have hleR : |P.lo t| + |P.hi t| + η ≤ R₁ := by
                  have hmem : |P.lo t| + |P.hi t| + η ≤ ∑ s : Fin n, (|P.lo s| + |P.hi s| + η) :=
                    Finset.single_le_sum (f := fun s : Fin n => |P.lo s| + |P.hi s| + η)
                      (fun s _ => by linarith [abs_nonneg (P.lo s), abs_nonneg (P.hi s)])
                      (Finset.mem_univ t)
                  dsimp only [R₁]; linarith
                rw [ite_eq_right]
                rintro ⟨h1, h2⟩
                have habs : |y t| ≤ |P.lo t| + |P.hi t| + η := by
                  rw [abs_le]
                  constructor
                  · linarith [neg_abs_le (P.lo t), abs_nonneg (P.hi t)]
                  · linarith [le_abs_self (P.hi t), abs_nonneg (P.lo t)]
                linarith
              rw [h0, mul_zero]
      obtain ⟨L₁, g₁, R₁, hR₁_pos, hle1, hle2, hint1, husc1, hsupp1⟩ := hsingle
      refine ⟨L₁ ++ L'_sub, fun y => g₁ y + g'_usc y, max R₁ R', lt_max_of_lt_left hR₁_pos,
        fun y => by rw [evalStep_append]; linarith [hle1 y, hle1' y],
        fun y => by
          have h2' := hle2' y
          simp only [evalStep, List.map_cons, List.sum_cons] at h2' ⊢
          linarith [hle2 y],
        by
          have hint1' := hint1
          have hint'' := hint'
          rw [stepInt_append]
          simp only [stepInt, List.map_cons, List.sum_cons] at hint1' hint'' ⊢
          linarith,
        fun y₀ => ?_,
        fun y ⟨t, ht⟩ => ?_⟩
      · obtain ⟨U₁, hU₁_open, hU₁_mem, hU₁_le⟩ := husc1 y₀
        obtain ⟨U', hU'_open, hU'_mem, hU'_le⟩ := husc' y₀
        exact ⟨U₁ ∩ U', hU₁_open.inter hU'_open, ⟨hU₁_mem, hU'_mem⟩,
          fun y hy => add_le_add (hU₁_le y hy.1) (hU'_le y hy.2)⟩
      · rw [evalStep_append, hsupp1 y ⟨t, lt_of_le_of_lt (le_max_left _ _) ht⟩,
          hsupp' y ⟨t, lt_of_le_of_lt (le_max_right _ _) ht⟩, add_zero]

/-- Heine–Borel exactness of the Daniell–Lebesgue upper integral on step functions. -/
lemma stepInt_le_of_le_tsum {n : ℕ} (L : List (ℝ × Box n)) (c : ℕ → ℝ) (B : ℕ → Box n)
    (hc : ∀ k, 0 ≤ c k)
    (hcov : ∀ y, ENNReal.ofReal (evalStep L y) ≤ ∑' k : ℕ, ENNReal.ofReal (c k * boxInd (B k) y)) :
    ENNReal.ofReal (stepInt L) ≤ ∑' k : ℕ, ENNReal.ofReal (c k * boxVol (B k)) := by
  by_cases htop : (∑' k : ℕ, ENNReal.ofReal (c k * boxVol (B k))) = ⊤
  · rw [htop]; exact le_top
  by_cases hpos : stepInt L ≤ 0
  · rw [ENNReal.ofReal_of_nonpos hpos]; exact zero_le
  push Not at hpos
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hεr : (0 : ℝ) < (ε : ℝ) := hε
  obtain ⟨L_sub, g_usc, R, hR_pos, hle_sub, hle_L, hint_sub, husc, hsupp⟩ :=
    exists_usc_lower_approx L (show 0 < (ε : ℝ) / 3 by linarith)
  -- Enlarge each cover box B k to open box O_k and half-open box B'_k
  have hη_ex : ∀ k : ℕ, ∃ η > 0,
      (∏ t : Fin n, ((B k).hi t - (B k).lo t + 2 * η)) ≤
        boxVol (B k) + ((ε : ℝ) / 6) * (1 / 2 : ℝ) ^ k / (c k + 1) := by
    intro k
    have hpos_k : 0 < ((ε : ℝ) / 6) * (1 / 2 : ℝ) ^ k / (c k + 1) := by
      have hck : 0 < c k + 1 := by linarith [hc k]
      positivity
    obtain ⟨η2, hη2_pos, hη2_vol⟩ := exists_enlarge_boxVol_le (B k) hpos_k
    refine ⟨η2 / 2, half_pos hη2_pos, ?_⟩
    convert hη2_vol using 1
    exact Finset.prod_congr rfl fun t _ => by ring
  choose η hη_pos hη_vol using hη_ex
  let O : ℕ → Set (Fin n → ℝ) := fun k =>
    { y | ∀ t, (B k).lo t - η k < y t ∧ y t < (B k).hi t + η k }
  have hO_open : ∀ k, IsOpen (O k) := fun k => by
    have hEq : O k = ⋂ t : Fin n,
      (fun y : Fin n → ℝ => y t) ⁻¹' Set.Ioo ((B k).lo t - η k) ((B k).hi t + η k) := by
      ext y; simp [O]
    rw [hEq]
    exact isOpen_iInter_of_finite fun t => isOpen_Ioo.preimage (continuous_apply t)
  let B' : ℕ → Box n := fun k =>
    ⟨fun t => (B k).lo t - η k, fun t => (B k).hi t + η k, fun t =>
      by linarith [(B k).le t, hη_pos k]⟩
  let indO : ℕ → (Fin n → ℝ) → ℝ := fun k y => if y ∈ O k then 1 else 0
  have hind_le_O : ∀ k y, boxInd (B k) y ≤ indO k y := by
    intro k y
    dsimp only [indO]
    by_cases hy : y ∈ O k
    · rw [ite_eq_left hy]; exact boxInd_le_one _ _
    · rw [ite_eq_right hy]
      simp only [O, Set.mem_ofPred_eq, not_forall] at hy
      obtain ⟨t, ht⟩ := hy
      have h0 : boxInd (B k) y = 0 := Finset.prod_eq_zero (Finset.mem_univ t) (by
        simp only [box1]
        exact ite_eq_right (by
          rintro ⟨h1, h2⟩
          exact ht ⟨by linarith [hη_pos k], by linarith [hη_pos k]⟩))
      linarith
  have hO_le_B' : ∀ k y, indO k y ≤ boxInd (B' k) y := by
    intro k y
    dsimp only [indO]
    by_cases hy : y ∈ O k
    · rw [ite_eq_left hy]
      have h1 : boxInd (B' k) y = 1 := Finset.prod_eq_one fun t _ => by
        simp only [box1, B']; rw [ite_eq_left ⟨(hy t).1.le, (hy t).2⟩]
      linarith
    · rw [ite_eq_right hy]; exact boxInd_nonneg _ _
  -- Compact cube K = [-R, R]^n and covering box K_box = [-R, R + 1)^n
  let K : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-R) R)
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  let K_box : Box n := ⟨fun _ => -R, fun _ => R + 1, fun _ => by linarith⟩
  have hKbox_vol_pos : 0 < boxVol K_box := by
    simp only [boxVol, K_box]
    exact Finset.prod_pos fun _ _ => by linarith
  let ε₀ : ℝ := ((ε : ℝ) / 3) / boxVol K_box
  have hε₀_pos : 0 < ε₀ := div_pos (by linarith) hKbox_vol_pos
  -- For every y₀ ∈ K, find N_{y₀} and an open neighborhood W_{y₀} where g_usc y < ∑_{k < N} c k
  -- indO k y + ε₀
  have hloc : ∀ y₀ : Fin n → ℝ, ∃ (N : ℕ) (W : Set (Fin n → ℝ)),
      IsOpen W ∧ y₀ ∈ W ∧ ∀ y ∈ W, g_usc y ≤ (∑ k ∈ Finset.range N, c k * indO k y) + ε₀ := by
    intro y₀
    -- First find N such that g_usc y₀ < (∑ k < N, c k * indO k y₀) + ε₀
    have hN_ex : ∃ N : ℕ, g_usc y₀ < (∑ k ∈ Finset.range N, c k * indO k y₀) + ε₀ := by
      by_cases hgy : g_usc y₀ ≤ 0
      · exact ⟨0, by simp; linarith⟩
      push Not at hgy
      have hcov_O : ENNReal.ofReal (g_usc y₀) ≤ ∑' k : ℕ, ENNReal.ofReal (c k * indO k y₀) := by
        calc ENNReal.ofReal (g_usc y₀)
            ≤ ENNReal.ofReal (evalStep L y₀) := ENNReal.ofReal_le_ofReal (hle_L y₀)
          _ ≤ ∑' k : ℕ, ENNReal.ofReal (c k * boxInd (B k) y₀) := hcov y₀
          _ ≤ ∑' k : ℕ, ENNReal.ofReal (c k * indO k y₀) :=
              tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal
                (mul_le_mul_of_nonneg_left (hind_le_O k y₀) (hc k))
      have hlt_tsum : ENNReal.ofReal (g_usc y₀ - ε₀) < ∑' k : ℕ,
        ENNReal.ofReal (c k * indO k y₀) := by
        refine lt_of_lt_of_le ?_ hcov_O
        exact (ENNReal.ofReal_lt_ofReal_iff hgy).mpr (by linarith)
      rw [ENNReal.tsum_eq_iSup_nat] at hlt_tsum
      obtain ⟨N, hN⟩ := lt_iSup_iff.mp hlt_tsum
      refine ⟨N, ?_⟩
      have hnn : ∀ k ∈ Finset.range N, 0 ≤ c k * indO k y₀ := fun k _ => by
        dsimp only [indO]; split_ifs <;> [exact mul_nonneg (hc k) zero_le_one; simp]
      rw [← ENNReal.ofReal_sum_of_nonneg hnn] at hN
      have hsum_pos : 0 < ∑ k ∈ Finset.range N, c k * indO k y₀ := by
        by_contra hle0; push Not at hle0
        rw [ENNReal.ofReal_of_nonpos hle0] at hN
        exact absurd hN (not_lt.mpr (zero_le))
      have hlt_r := (ENNReal.ofReal_lt_ofReal_iff hsum_pos).mp hN
      linarith
    obtain ⟨N, hN⟩ := hN_ex
    obtain ⟨U, hU_open, hU_mem, hU_le⟩ := husc y₀
    let V : Set (Fin n → ℝ) := ⋂ k ∈ (Finset.range N).filter (fun k => y₀ ∈ O k), O k
    have hV_open : IsOpen V := isOpen_biInter_finset fun k _ => hO_open k
    have hV_mem : y₀ ∈ V := by
      simp only [V, Set.mem_iInter, Finset.mem_filter]
      intro k hk; exact hk.2
    refine ⟨N, U ∩ V, hU_open.inter hV_open, ⟨hU_mem, hV_mem⟩, fun y hy => ?_⟩
    have hsum_le : ∑ k ∈ Finset.range N, c k * indO k y₀ ≤ ∑ k ∈ Finset.range N, c k * indO k y :=
      by
      refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (hc k)
      dsimp only [indO]
      by_cases hy₀k : y₀ ∈ O k
      · have hyk : y ∈ O k := by
          have hv := hy.2
          simp only [V, Set.mem_iInter, Finset.mem_filter] at hv
          exact hv k ⟨hk, hy₀k⟩
        rw [ite_eq_left hy₀k, ite_eq_left hyk]
      · rw [ite_eq_right hy₀k]; split_ifs <;> norm_num
    linarith [hU_le y hy.1]
  choose Ny Wy hWy_open hWy_mem hWy_le using hloc
  have hcover : K ⊆ ⋃ y₀ ∈ K, Wy y₀ := fun y₀ hy₀ => Set.mem_biUnion hy₀ (hWy_mem y₀)
  obtain ⟨s, _hsK, hs_fin, hs_cov⟩ :=
    hK_compact.elim_finite_subcover_image (fun y₀ _ => hWy_open y₀) hcover
  let sFin : Finset (Fin n → ℝ) := hs_fin.toFinset
  let M : ℕ := sFin.sup Ny
  -- Compare evalStep L_sub against the finite step function ∑_{k < M} c_k 1_{B'_k} + ε₀ 1_{K_box}
  let L_cov : List (ℝ × Box n) :=
    (ε₀, K_box) :: (List.range M).map (fun k => (c k, B' k))
  have heval_cov : ∀ y, evalStep L_cov y =
      ε₀ * boxInd K_box y + ∑ k ∈ Finset.range M, c k * boxInd (B' k) y := by
    intro y
    simp only [L_cov, evalStep, List.map_cons, List.sum_cons, List.map_map]
    rfl
  have hstep_cov : stepInt L_cov =
      ε₀ * boxVol K_box + ∑ k ∈ Finset.range M, c k * boxVol (B' k) := by
    simp only [L_cov, stepInt, List.map_cons, List.sum_cons, List.map_map]
    rfl
  have hpt_le : ∀ y, evalStep L_sub y ≤ evalStep L_cov y := by
    intro y
    rw [heval_cov]
    by_cases hyK : y ∈ K
    · obtain ⟨y₀, hy₀s, hyW⟩ := Set.mem_iUnion₂.mp (hs_cov hyK)
      have hNy_le : Ny y₀ ≤ M := Finset.le_sup (f := Ny) (hs_fin.mem_toFinset.mpr hy₀s)
      have hK1 : boxInd K_box y = 1 := Finset.prod_eq_one fun t _ => by
        simp only [box1, K_box]
        have ht := hyK t (Set.mem_univ t)
        rw [ite_eq_left ⟨ht.1, by linarith [ht.2]⟩]
      have hsum1 : ∑ k ∈ Finset.range (Ny y₀), c k * indO k y ≤
          ∑ k ∈ Finset.range M, c k * indO k y :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNy_le) fun k _ _ => by
          dsimp only [indO]; split_ifs <;> [exact mul_nonneg (hc k) zero_le_one; simp]
      have hsum2 : ∑ k ∈ Finset.range M, c k * indO k y ≤
          ∑ k ∈ Finset.range M, c k * boxInd (B' k) y :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hO_le_B' k y) (hc k)
      have hsub_le := hle_sub y
      have hW_le := hWy_le y₀ y hyW
      rw [hK1, mul_one]
      linarith
    · -- Outside K, evalStep L_sub y = 0
      have hout : ∃ t, R < |y t| := by
        simp only [K, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies, not_forall] at hyK
        obtain ⟨t, ht⟩ := hyK
        refine ⟨t, ?_⟩
        by_contra hle; push Not at hle
        exact ht (abs_le.mp hle)
      rw [hsupp y hout]
      have h1 : 0 ≤ ε₀ * boxInd K_box y := mul_nonneg hε₀_pos.le (boxInd_nonneg _ _)
      have h2 : 0 ≤ ∑ k ∈ Finset.range M, c k * boxInd (B' k) y :=
        Finset.sum_nonneg fun k _ => mul_nonneg (hc k) (boxInd_nonneg _ _)
      linarith
  have hint_le : stepInt L_sub ≤ stepInt L_cov := stepInt_le_of_eval_le hpt_le
  rw [hstep_cov] at hint_le
  have hε₀_cancel : ε₀ * boxVol K_box = (ε : ℝ) / 3 := div_mul_cancel₀ _ hKbox_vol_pos.ne'
  rw [hε₀_cancel] at hint_le
  -- Bound ∑_{k < M} c k * boxVol (B' k) in ℝ≥0∞
  have hfin_enn : ENNReal.ofReal (∑ k ∈ Finset.range M, c k * boxVol (B' k)) ≤
      (∑' k : ℕ, ENNReal.ofReal (c k * boxVol (B k))) + ENNReal.ofReal ((ε : ℝ) / 3) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (hc k) (boxVol_nonneg _))]
    have hvol_k : ∀ k : ℕ, ENNReal.ofReal (c k * boxVol (B' k)) ≤
        ENNReal.ofReal (c k * boxVol (B k)) + ENNReal.ofReal (((ε : ℝ) / 6) * (1 / 2 : ℝ) ^ k) := by
      intro k
      rw [← ENNReal.ofReal_add (mul_nonneg (hc k) (boxVol_nonneg _)) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hbv : boxVol (B' k) = ∏ t : Fin n, ((B k).hi t - (B k).lo t + 2 * η k) := by
        simp only [boxVol, B']; exact Finset.prod_congr rfl fun t _ => by ring
      rw [hbv]
      have hmul := mul_le_mul_of_nonneg_left (hη_vol k) (hc k)
      have hfrac : c k * (((ε : ℝ) / 6) * (1 / 2 : ℝ) ^ k / (c k + 1)) ≤
          ((ε : ℝ) / 6) * (1 / 2 : ℝ) ^ k := by
        have hck : 0 < c k + 1 := by linarith [hc k]
        have hnum : 0 ≤ ((ε : ℝ) / 6) * (1 / 2 : ℝ) ^ k := by positivity
        rw [mul_div_assoc', div_le_iff₀ hck]
        nlinarith [hc k]
      linarith
    have hgeom : (∑' k : ℕ, ENNReal.ofReal (((ε : ℝ) / 6) * (1 / 2 : ℝ) ^ k)) =
        ENNReal.ofReal ((ε : ℝ) / 3) := by
      have hsumm : Summable (fun k : ℕ => ((ε : ℝ) / 6) * (1 / 2 : ℝ) ^ k) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsumm, tsum_mul_left,
        tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      congr 1; ring
    calc ∑ k ∈ Finset.range M, ENNReal.ofReal (c k * boxVol (B' k))
        ≤ ∑ k ∈ Finset.range M, (ENNReal.ofReal (c k * boxVol (B k)) +
            ENNReal.ofReal (((ε : ℝ) / 6) * (1 / 2 : ℝ) ^ k)) :=
          Finset.sum_le_sum fun k _ => hvol_k k
      _ = (∑ k ∈ Finset.range M, ENNReal.ofReal (c k * boxVol (B k))) +
          (∑ k ∈ Finset.range M, ENNReal.ofReal (((ε : ℝ) / 6) * (1 / 2 : ℝ) ^ k)) :=
          Finset.sum_add_distrib
      _ ≤ (∑' k : ℕ, ENNReal.ofReal (c k * boxVol (B k))) +
          (∑' k : ℕ, ENNReal.ofReal (((ε : ℝ) / 6) * (1 / 2 : ℝ) ^ k)) :=
          add_le_add (sum_le_tsum _) (sum_le_tsum _)
      _ = (∑' k : ℕ, ENNReal.ofReal (c k * boxVol (B k))) + ENNReal.ofReal ((ε : ℝ) / 3) := by
          rw [hgeom]
  have hfinal_r : stepInt L ≤ (∑ k ∈ Finset.range M, c k * boxVol (B' k)) + 2 * ((ε : ℝ) / 3) := by
    linarith
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range M, c k * boxVol (B' k) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hc k) (boxVol_nonneg _)
  calc ENNReal.ofReal (stepInt L)
      ≤ ENNReal.ofReal ((∑ k ∈ Finset.range M, c k * boxVol (B' k)) + 2 * ((ε : ℝ) / 3)) :=
        ENNReal.ofReal_le_ofReal hfinal_r
    _ = ENNReal.ofReal (∑ k ∈ Finset.range M, c k * boxVol (B' k)) +
        ENNReal.ofReal (2 * ((ε : ℝ) / 3)) :=
        ENNReal.ofReal_add hsum_nn (by positivity)
    _ ≤ ((∑' k : ℕ, ENNReal.ofReal (c k * boxVol (B k))) + ENNReal.ofReal ((ε : ℝ) / 3)) +
        ENNReal.ofReal (2 * ((ε : ℝ) / 3)) := add_le_add hfin_enn le_rfl
    _ = (∑' k : ℕ, ENNReal.ofReal (c k * boxVol (B k))) +
        (ENNReal.ofReal ((ε : ℝ) / 3) + ENNReal.ofReal (2 * ((ε : ℝ) / 3))) := add_assoc _ _ _
    _ = (∑' k : ℕ, ENNReal.ofReal (c k * boxVol (B k))) + (ε : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        have h3 : (ε : ℝ) / 3 + 2 * ((ε : ℝ) / 3) = (ε : ℝ) := by ring
        rw [h3, ENNReal.ofReal_coe_nnreal]

/-- Exact norm bound on step integrals: `|stepInt L| ≤ upperInt (|evalStep L|)`. -/
lemma abs_stepInt_le_upperInt {n : ℕ} (L : List (ℝ × Box n)) :
    ENNReal.ofReal |stepInt L| ≤ upperInt (fun y => ENNReal.ofReal |evalStep L y|) := by
  refine le_sInf ?_
  rintro v ⟨c, B, hc, hcov, rfl⟩
  have hpos_le : ENNReal.ofReal (stepInt L) ≤ ∑' k : ℕ, ENNReal.ofReal (c k * boxVol (B k)) :=
    stepInt_le_of_le_tsum L c B hc fun y =>
      le_trans (ENNReal.ofReal_le_ofReal (le_abs_self _)) (hcov y)
  have hneg_le : ENNReal.ofReal (-stepInt L) ≤ ∑' k : ℕ, ENNReal.ofReal (c k * boxVol (B k)) := by
    have hLneg : stepInt (scaleStep (-1) L) = -stepInt L := by rw [stepInt_scale]; ring
    rw [← hLneg]
    refine stepInt_le_of_le_tsum (scaleStep (-1) L) c B hc fun y => ?_
    rw [evalStep_scale]
    exact le_trans (ENNReal.ofReal_le_ofReal (by
      rw [show (-1 : ℝ) * evalStep L y = -evalStep L y by ring]
      exact neg_le_abs _)) (hcov y)
  rcases le_total 0 (stepInt L) with h | h
  · rwa [abs_of_nonneg h]
  · rwa [abs_of_nonpos h]

lemma upperInt_step_lt_top {n : ℕ} (L : List (ℝ × Box n)) :
    upperInt (fun y => ENNReal.ofReal |evalStep L y|) < ⊤ := by
  induction L with
  | nil => simp [evalStep, upperInt_zero]
  | cons p L ih =>
      have htri : ∀ y, ENNReal.ofReal |evalStep (p :: L) y| ≤
          ENNReal.ofReal (|p.1| * boxInd p.2 y) + ENNReal.ofReal |evalStep L y| := by
        intro y
        rw [← ENNReal.ofReal_add (mul_nonneg (abs_nonneg p.1) (boxInd_nonneg p.2 y)) (abs_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [evalStep, List.map_cons, List.sum_cons]
        calc |p.1 * boxInd p.2 y + evalStep L y|
            ≤ |p.1 * boxInd p.2 y| + |evalStep L y| := abs_add_le _ _
          _ = |p.1| * boxInd p.2 y + |evalStep L y| := by
              rw [abs_mul, abs_of_nonneg (boxInd_nonneg p.2 y)]
      have hle : upperInt (fun y => ENNReal.ofReal |evalStep (p :: L) y|) ≤
          upperInt (fun y => ENNReal.ofReal (|p.1| * boxInd p.2 y)) +
          upperInt (fun y => ENNReal.ofReal |evalStep L y|) :=
        le_trans (upperInt_mono htri) (upperInt_add_le _ _)
      refine lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr ⟨?_, ih⟩)
      exact lt_of_le_of_lt (upperInt_boxInd_le (abs_nonneg p.1) p.2) ENNReal.ofReal_lt_top

/-- Exact Daniell–Lebesgue integrability on `ℝⁿ := Fin n → ℝ`. -/
def IsLebInt {n : ℕ} (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ ε > 0, ∃ L : List (ℝ × Box n),
    upperInt (fun y => ENNReal.ofReal |f y - evalStep L y|) < ENNReal.ofReal ε

lemma stepInt_diff_lt_of_upperInt {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    {L₁ L₂ : List (ℝ × Box n)} {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (h1 : upperInt (fun y => ENNReal.ofReal |f y - evalStep L₁ y|) < ENNReal.ofReal ε₁)
    (h2 : upperInt (fun y => ENNReal.ofReal |f y - evalStep L₂ y|) < ENNReal.ofReal ε₂) :
    |stepInt L₁ - stepInt L₂| < ε₁ + ε₂ := by
  let Ldiff := L₁ ++ scaleStep (-1) L₂
  have hstep : stepInt Ldiff = stepInt L₁ - stepInt L₂ := by
    simp only [Ldiff, stepInt_append, stepInt_scale]; ring
  have heval : ∀ y, |evalStep Ldiff y| ≤ |f y - evalStep L₁ y| + |f y - evalStep L₂ y| := by
    intro y
    simp only [Ldiff, evalStep_append, evalStep_scale]
    have hEq : evalStep L₁ y + (-1) * evalStep L₂ y =
      (f y - evalStep L₂ y) - (f y - evalStep L₁ y) := by ring
    rw [hEq]
    calc |(f y - evalStep L₂ y) - (f y - evalStep L₁ y)|
        ≤ |f y - evalStep L₂ y| + |f y - evalStep L₁ y| := abs_sub _ _
      _ = |f y - evalStep L₁ y| + |f y - evalStep L₂ y| := add_comm _ _
  have hlt : ENNReal.ofReal |stepInt L₁ - stepInt L₂| < ENNReal.ofReal (ε₁ + ε₂) := by
    rw [← hstep]
    calc ENNReal.ofReal |stepInt Ldiff|
        ≤ upperInt (fun y => ENNReal.ofReal |evalStep Ldiff y|) := abs_stepInt_le_upperInt Ldiff
      _ ≤ upperInt (fun y =>
        ENNReal.ofReal |f y - evalStep L₁ y| + ENNReal.ofReal |f y - evalStep L₂ y|) :=
          upperInt_mono fun y => by
            rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
            exact ENNReal.ofReal_le_ofReal (heval y)
      _ ≤ upperInt (fun y => ENNReal.ofReal |f y - evalStep L₁ y|) +
          upperInt (fun y => ENNReal.ofReal |f y - evalStep L₂ y|) := upperInt_add_le _ _
      _ < ENNReal.ofReal ε₁ + ENNReal.ofReal ε₂ := ENNReal.add_lt_add h1 h2
      _ = ENNReal.ofReal (ε₁ + ε₂) := (ENNReal.ofReal_add hε₁.le hε₂.le).symm
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hlt

lemma exists_unique_lebInt {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : IsLebInt f) :
    ∃! I : ℝ, ∀ ε > 0, ∀ L : List (ℝ × Box n),
      upperInt (fun y => ENNReal.ofReal |f y - evalStep L y|) < ENNReal.ofReal ε →
      |I - stepInt L| ≤ ε := by
  have hseq : ∀ k : ℕ, ∃ L : List (ℝ × Box n),
      upperInt (fun y => ENNReal.ofReal |f y - evalStep L y|) <
        ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
    fun k => hf _ (by positivity)
  choose Lk hLk using hseq
  have hcauchy : CauchySeq (fun k => stepInt (Lk k)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
    refine ⟨N, fun m hm k hk => ?_⟩
    rw [Real.dist_eq]
    have h1 : 1 / ((m : ℝ) + 1) < ε / 2 := by
      have hm1 : (2 / ε) < (m : ℝ) + 1 := by
        have hmN : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
      have := (div_lt_iff₀ hε).mp hm1
      linarith
    have h2 : 1 / ((k : ℝ) + 1) < ε / 2 := by
      have hk1 : (2 / ε) < (k : ℝ) + 1 := by
        have hkN : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
      have := (div_lt_iff₀ hε).mp hk1
      linarith
    have hdiff := stepInt_diff_lt_of_upperInt (by positivity) (by positivity) (hLk m) (hLk k)
    linarith
  obtain ⟨I, hI_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨I, ?_, ?_⟩
  · intro ε hε L hL
    have hle_all : ∀ δ > 0, |I - stepInt L| ≤ ε + δ := by
      intro δ hδ
      rw [Metric.tendsto_atTop] at hI_lim
      obtain ⟨N₁, hN₁⟩ := hI_lim (δ / 2) (half_pos hδ)
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / δ)
      let k := max N₁ N₂
      have hdist := hN₁ k (le_max_left _ _)
      rw [Real.dist_eq] at hdist
      have hk_small : 1 / ((k : ℝ) + 1) < δ / 2 := by
        have hk2 : (2 / δ) < (k : ℝ) + 1 := by
          have hkN : (N₂ : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right N₁ N₂
          linarith
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
        have := (div_lt_iff₀ hδ).mp hk2
        linarith
      have hdiff := stepInt_diff_lt_of_upperInt (by positivity) hε (hLk k) hL
      have htri : |I - stepInt L| ≤ |stepInt (Lk k) - I| + |stepInt (Lk k) - stepInt L| := by
        calc |I - stepInt L|
            = |(I - stepInt (Lk k)) + (stepInt (Lk k) - stepInt L)| := by congr 1; ring
          _ ≤ |I - stepInt (Lk k)| + |stepInt (Lk k) - stepInt L| := abs_add_le _ _
          _ = |stepInt (Lk k) - I| + |stepInt (Lk k) - stepInt L| := by rw [abs_sub_comm]
      linarith
    by_contra hgt
    push Not at hgt
    have := hle_all ((|I - stepInt L| - ε) / 2) (by linarith)
    linarith
  · intro J hJ
    by_contra hne
    have hpos : 0 < |J - I| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨L, hL⟩ := hf (|J - I| / 3) (by linarith)
    have h1 := hJ (|J - I| / 3) (by linarith) L hL
    have h2 : |I - stepInt L| ≤ |J - I| / 3 := by
      -- reuse proof above via limit
      have hle_all : ∀ δ > 0, |I - stepInt L| ≤ |J - I| / 3 + δ := by
        intro δ hδ
        rw [Metric.tendsto_atTop] at hI_lim
        obtain ⟨N₁, hN₁⟩ := hI_lim (δ / 2) (half_pos hδ)
        obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / δ)
        let k := max N₁ N₂
        have hdist := hN₁ k (le_max_left _ _)
        rw [Real.dist_eq] at hdist
        have hk_small : 1 / ((k : ℝ) + 1) < δ / 2 := by
          have hk2 : (2 / δ) < (k : ℝ) + 1 := by
            have hkN : (N₂ : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right N₁ N₂
            linarith
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
          have := (div_lt_iff₀ hδ).mp hk2
          linarith
        have hdiff := stepInt_diff_lt_of_upperInt (by positivity) (by linarith) (hLk k) hL
        have htri : |I - stepInt L| ≤ |stepInt (Lk k) - I| + |stepInt (Lk k) - stepInt L| := by
          calc |I - stepInt L|
              = |(I - stepInt (Lk k)) + (stepInt (Lk k) - stepInt L)| := by congr 1; ring
            _ ≤ |I - stepInt (Lk k)| + |stepInt (Lk k) - stepInt L| := abs_add_le _ _
            _ = |stepInt (Lk k) - I| + |stepInt (Lk k) - stepInt L| := by rw [abs_sub_comm]
        linarith
      by_contra hgt; push Not at hgt
      have := hle_all ((|I - stepInt L| - |J - I| / 3) / 2) (by linarith)
      linarith
    have htri : |J - I| ≤ |J - stepInt L| + |I - stepInt L| := by
      calc |J - I| = |(J - stepInt L) - (I - stepInt L)| := by congr 1; ring
        _ ≤ |J - stepInt L| + |I - stepInt L| := abs_sub _ _
    linarith

/-- Exact Daniell–Lebesgue integral on `ℝⁿ := Fin n → ℝ`. -/
noncomputable def lebInt {n : ℕ} (f : (Fin n → ℝ) → ℝ) : ℝ :=
  open Classical in
  if h : IsLebInt f then Classical.choose (exists_unique_lebInt h) else 0

lemma lebInt_spec {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : IsLebInt f)
    {ε : ℝ} (hε : 0 < ε) {L : List (ℝ × Box n)}
    (hL : upperInt (fun y => ENNReal.ofReal |f y - evalStep L y|) < ENNReal.ofReal ε) :
    |lebInt f - stepInt L| ≤ ε := by
  classical
  simp only [lebInt, dite_eq_left hf]
  exact (Classical.choose_spec (exists_unique_lebInt hf)).1 ε hε L hL

attribute [irreducible] lebInt

lemma lebInt_eq_of_approx {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : IsLebInt f) {I : ℝ}
    (happrox : ∀ ε > 0, ∃ L : List (ℝ × Box n),
      upperInt (fun y => ENNReal.ofReal |f y - evalStep L y|) < ENNReal.ofReal ε ∧
      |I - stepInt L| ≤ ε) :
    lebInt f = I := by
  by_contra hne
  have hpos : 0 < |lebInt f - I| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨L, hL, hIL⟩ := happrox (|lebInt f - I| / 3) (by linarith)
  have h1 := lebInt_spec hf (by linarith) hL
  have htri : |lebInt f - I| ≤ |lebInt f - stepInt L| + |I - stepInt L| := by
    calc |lebInt f - I| = |(lebInt f - stepInt L) - (I - stepInt L)| := by congr 1; ring
      _ ≤ |lebInt f - stepInt L| + |I - stepInt L| := abs_sub _ _
  linarith

lemma isLebInt_step {n : ℕ} (L : List (ℝ × Box n)) : IsLebInt (evalStep L) := by
  intro ε hε
  refine ⟨L, ?_⟩
  simp only [sub_self, abs_zero, ENNReal.ofReal_zero]
  rw [upperInt_zero]
  exact ENNReal.ofReal_pos.mpr hε

lemma lebInt_step {n : ℕ} (L : List (ℝ × Box n)) : lebInt (evalStep L) = stepInt L := by
  refine lebInt_eq_of_approx (isLebInt_step L) fun ε hε => ⟨L, ?_, by simp [hε.le]⟩
  simp only [sub_self, abs_zero, ENNReal.ofReal_zero]
  rw [upperInt_zero]
  exact ENNReal.ofReal_pos.mpr hε

lemma isLebInt_zero {n : ℕ} : IsLebInt (fun _ : Fin n → ℝ => (0 : ℝ)) := isLebInt_step []
lemma lebInt_zero {n : ℕ} : lebInt (fun _ : Fin n → ℝ => (0 : ℝ)) = 0 := lebInt_step []

lemma isLebInt_upperInt_lt_top {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : IsLebInt f) :
    upperInt (fun y => ENNReal.ofReal |f y|) < ⊤ := by
  obtain ⟨L, hL⟩ := hf 1 one_pos
  have htri : ∀ y, ENNReal.ofReal |f y| ≤
      ENNReal.ofReal |f y - evalStep L y| + ENNReal.ofReal |evalStep L y| := by
    intro y
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc |f y| = |(f y - evalStep L y) + evalStep L y| := by congr 1; ring
      _ ≤ |f y - evalStep L y| + |evalStep L y| := abs_add_le _ _
  have hle := le_trans (upperInt_mono htri) (upperInt_add_le _ _)
  exact lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr ⟨lt_trans hL ENNReal.ofReal_lt_top,
    upperInt_step_lt_top L⟩)

lemma isLebInt_of_approx_isLebInt {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (h : ∀ ε > 0, ∃ g : (Fin n → ℝ) → ℝ, IsLebInt g ∧
      upperInt (fun y => ENNReal.ofReal |f y - g y|) < ENNReal.ofReal ε) :
    IsLebInt f := by
  intro ε hε
  obtain ⟨g, hg, hfg⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨L, hgL⟩ := hg (ε / 2) (half_pos hε)
  refine ⟨L, ?_⟩
  have htri : ∀ y, ENNReal.ofReal |f y - evalStep L y| ≤
      ENNReal.ofReal |f y - g y| + ENNReal.ofReal |g y - evalStep L y| := by
    intro y
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc |f y - evalStep L y| = |(f y - g y) + (g y - evalStep L y)| := by congr 1; ring
      _ ≤ |f y - g y| + |g y - evalStep L y| := abs_add_le _ _
  calc upperInt (fun y => ENNReal.ofReal |f y - evalStep L y|)
      ≤ upperInt (fun y => ENNReal.ofReal |f y - g y| + ENNReal.ofReal |g y - evalStep L y|) :=
        upperInt_mono htri
    _ ≤ upperInt (fun y => ENNReal.ofReal |f y - g y|) +
        upperInt (fun y => ENNReal.ofReal |g y - evalStep L y|) := upperInt_add_le _ _
    _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add hfg hgL
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le]; ring_nf

lemma isLebInt_congr {n : ℕ} {f g : (Fin n → ℝ) → ℝ} (hf : IsLebInt f) (heq : ∀ y, f y = g y) :
    IsLebInt g := by
  have hfg : f = g := funext heq; exact hfg ▸ hf

lemma lebInt_congr {n : ℕ} {f g : (Fin n → ℝ) → ℝ} (heq : ∀ y, f y = g y) :
    lebInt f = lebInt g := by
  have hfg : f = g := funext heq; rw [hfg]

lemma isLebInt_add {n : ℕ} {f g : (Fin n → ℝ) → ℝ} (hf : IsLebInt f) (hg : IsLebInt g) :
    IsLebInt (fun y => f y + g y) := by
  intro ε hε
  obtain ⟨Lf, hLf⟩ := hf (ε / 2) (half_pos hε)
  obtain ⟨Lg, hLg⟩ := hg (ε / 2) (half_pos hε)
  refine ⟨Lf ++ Lg, ?_⟩
  have htri : ∀ y, ENNReal.ofReal |f y + g y - evalStep (Lf ++ Lg) y| ≤
      ENNReal.ofReal |f y - evalStep Lf y| + ENNReal.ofReal |g y - evalStep Lg y| := by
    intro y
    rw [evalStep_append, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc |f y + g y - (evalStep Lf y + evalStep Lg y)|
        = |(f y - evalStep Lf y) + (g y - evalStep Lg y)| := by congr 1; ring
      _ ≤ |f y - evalStep Lf y| + |g y - evalStep Lg y| := abs_add_le _ _
  calc upperInt (fun y => ENNReal.ofReal |f y + g y - evalStep (Lf ++ Lg) y|)
      ≤ upperInt (fun y =>
        ENNReal.ofReal |f y - evalStep Lf y| + ENNReal.ofReal |g y - evalStep Lg y|) :=
        upperInt_mono htri
    _ ≤ upperInt (fun y => ENNReal.ofReal |f y - evalStep Lf y|) +
        upperInt (fun y => ENNReal.ofReal |g y - evalStep Lg y|) := upperInt_add_le _ _
    _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add hLf hLg
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le]; ring_nf

lemma lebInt_add {n : ℕ} {f g : (Fin n → ℝ) → ℝ} (hf : IsLebInt f) (hg : IsLebInt g) :
    lebInt (fun y => f y + g y) = lebInt f + lebInt g := by
  refine lebInt_eq_of_approx (isLebInt_add hf hg) fun ε hε => ?_
  obtain ⟨Lf, hLf⟩ := hf (ε / 2) (half_pos hε)
  obtain ⟨Lg, hLg⟩ := hg (ε / 2) (half_pos hε)
  refine ⟨Lf ++ Lg, ?_, ?_⟩
  · have htri : ∀ y, ENNReal.ofReal |f y + g y - evalStep (Lf ++ Lg) y| ≤
        ENNReal.ofReal |f y - evalStep Lf y| + ENNReal.ofReal |g y - evalStep Lg y| := by
      intro y
      rw [evalStep_append, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc |f y + g y - (evalStep Lf y + evalStep Lg y)|
          = |(f y - evalStep Lf y) + (g y - evalStep Lg y)| := by congr 1; ring
        _ ≤ |f y - evalStep Lf y| + |g y - evalStep Lg y| := abs_add_le _ _
    calc upperInt (fun y => ENNReal.ofReal |f y + g y - evalStep (Lf ++ Lg) y|)
        ≤ upperInt (fun y =>
          ENNReal.ofReal |f y - evalStep Lf y| + ENNReal.ofReal |g y - evalStep Lg y|) :=
          upperInt_mono htri
      _ ≤ upperInt (fun y => ENNReal.ofReal |f y - evalStep Lf y|) +
          upperInt (fun y => ENNReal.ofReal |g y - evalStep Lg y|) := upperInt_add_le _ _
      _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add hLf hLg
      _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le]; ring_nf
  · rw [stepInt_append]
    have h1 := lebInt_spec hf (half_pos hε) hLf
    have h2 := lebInt_spec hg (half_pos hε) hLg
    calc |lebInt f + lebInt g - (stepInt Lf + stepInt Lg)|
        = |(lebInt f - stepInt Lf) + (lebInt g - stepInt Lg)| := by congr 1; ring
      _ ≤ |lebInt f - stepInt Lf| + |lebInt g - stepInt Lg| := abs_add_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
      _ = ε := by ring

lemma isLebInt_smul {n : ℕ} (c : ℝ) {f : (Fin n → ℝ) → ℝ} (hf : IsLebInt f) :
    IsLebInt (fun y => c * f y) := by
  by_cases hc : c = 0
  · subst hc; simpa using isLebInt_zero
  intro ε hε
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  obtain ⟨L, hL⟩ := hf (ε / |c|) (div_pos hε hc_pos)
  refine ⟨scaleStep c L, ?_⟩
  have heq : (fun y => ENNReal.ofReal |c * f y - evalStep (scaleStep c L) y|) =
      (fun y => ENNReal.ofReal |c| * ENNReal.ofReal |f y - evalStep L y|) := by
    ext y
    rw [evalStep_scale, ← mul_sub, abs_mul, ENNReal.ofReal_mul (abs_nonneg c)]
  rw [heq, upperInt_smul_eq hc_pos]
  calc ENNReal.ofReal |c| * upperInt (fun y => ENNReal.ofReal |f y - evalStep L y|)
      < ENNReal.ofReal |c| * ENNReal.ofReal (ε / |c|) :=
        ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hc_pos).ne' ENNReal.ofReal_ne_top hL
    _ = ENNReal.ofReal (|c| * (ε / |c|)) := (ENNReal.ofReal_mul (abs_nonneg c)).symm
    _ = ENNReal.ofReal ε := by rw [mul_div_cancel₀ _ hc_pos.ne']

lemma lebInt_smul {n : ℕ} (c : ℝ) {f : (Fin n → ℝ) → ℝ} (hf : IsLebInt f) :
    lebInt (fun y => c * f y) = c * lebInt f := by
  by_cases hc : c = 0
  · subst hc; simp [lebInt_zero]
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  refine lebInt_eq_of_approx (isLebInt_smul c hf) fun ε hε => ?_
  obtain ⟨L, hL⟩ := hf (ε / |c|) (div_pos hε hc_pos)
  refine ⟨scaleStep c L, ?_, ?_⟩
  · have heq : (fun y => ENNReal.ofReal |c * f y - evalStep (scaleStep c L) y|) =
        (fun y => ENNReal.ofReal |c| * ENNReal.ofReal |f y - evalStep L y|) := by
      ext y; rw [evalStep_scale, ← mul_sub, abs_mul, ENNReal.ofReal_mul (abs_nonneg c)]
    rw [heq, upperInt_smul_eq hc_pos]
    calc ENNReal.ofReal |c| * upperInt (fun y => ENNReal.ofReal |f y - evalStep L y|)
        < ENNReal.ofReal |c| * ENNReal.ofReal (ε / |c|) :=
          ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hc_pos).ne' ENNReal.ofReal_ne_top hL
      _ = ENNReal.ofReal (|c| * (ε / |c|)) := (ENNReal.ofReal_mul (abs_nonneg c)).symm
      _ = ENNReal.ofReal ε := by rw [mul_div_cancel₀ _ hc_pos.ne']
  · rw [stepInt_scale, ← mul_sub, abs_mul]
    have h1 := lebInt_spec hf (div_pos hε hc_pos) hL
    calc |c| * |lebInt f - stepInt L| ≤ |c| * (ε / |c|) := mul_le_mul_of_nonneg_left h1 hc_pos.le
      _ = ε := mul_div_cancel₀ _ hc_pos.ne'

lemma isLebInt_sub {n : ℕ} {f g : (Fin n → ℝ) → ℝ} (hf : IsLebInt f) (hg : IsLebInt g) :
    IsLebInt (fun y => f y - g y) := by
  convert isLebInt_add hf (isLebInt_smul (-1) hg) using 1; ext y; ring

lemma lebInt_sub {n : ℕ} {f g : (Fin n → ℝ) → ℝ} (hf : IsLebInt f) (hg : IsLebInt g) :
    lebInt (fun y => f y - g y) = lebInt f - lebInt g := by
  have heq : (fun y => f y - g y) = (fun y => f y + (-1) * g y) := by ext y; ring
  rw [heq, lebInt_add hf (isLebInt_smul (-1) hg), lebInt_smul (-1) hg]; ring

lemma isLebInt_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → (Fin n → ℝ) → ℝ) (hf : ∀ i ∈ s, IsLebInt (f i)) :
    IsLebInt (fun y => ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLebInt_zero
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact isLebInt_add (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma lebInt_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → (Fin n → ℝ) → ℝ) (hf : ∀ i ∈ s, IsLebInt (f i)) :
    lebInt (fun y => ∑ i ∈ s, f i y) = ∑ i ∈ s, lebInt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lebInt_zero]
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have h1 := hf a (Finset.mem_insert_self a s)
      have h2 := isLebInt_finset_sum s f fun i hi => hf i (Finset.mem_insert_of_mem hi)
      rw [lebInt_add h1 h2, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma lebInt_nonneg {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : IsLebInt f) (hnn : ∀ y, 0 ≤ f y) :
    0 ≤ lebInt f := by
  by_contra hlt
  push Not at hlt
  let ε := -lebInt f / 3
  have hε : 0 < ε := by dsimp only [ε]; linarith
  obtain ⟨L, hL⟩ := hf ε hε
  have hspec := lebInt_spec hf hε hL
  -- Bound -stepInt L ≤ upperInt |f - evalStep L| < ε
  have hneg_le : ENNReal.ofReal (-stepInt L) < ENNReal.ofReal ε := by
    have hLneg : stepInt (scaleStep (-1) L) = -stepInt L := by rw [stepInt_scale]; ring
    rw [← hLneg]
    have h1 : ENNReal.ofReal (stepInt (scaleStep (-1) L)) ≤
        upperInt (fun y => ENNReal.ofReal |f y - evalStep L y|) := by
      refine le_sInf ?_
      rintro v ⟨c, B, hc, hcov, rfl⟩
      refine stepInt_le_of_le_tsum (scaleStep (-1) L) c B hc fun y => ?_
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hcov y)
      rw [evalStep_scale]
      have hfy := hnn y
      have hle : (-1) * evalStep L y ≤ f y - evalStep L y := by linarith
      exact le_trans hle (le_abs_self _)
    exact lt_of_le_of_lt h1 hL
  have hstep_ge : -stepInt L < ε := (ENNReal.ofReal_lt_ofReal_iff hε).mp hneg_le
  have h1 := (abs_le.mp hspec).1
  dsimp only [ε] at hstep_ge h1
  linarith

lemma lebInt_mono {n : ℕ} {f g : (Fin n → ℝ) → ℝ} (hf : IsLebInt f) (hg : IsLebInt g)
    (hle : ∀ y, f y ≤ g y) : lebInt f ≤ lebInt g := by
  have hnn : 0 ≤ lebInt (fun y => g y - f y) :=
    lebInt_nonneg (isLebInt_sub hg hf) fun y => sub_nonneg.mpr (hle y)
  rw [lebInt_sub hg hf] at hnn
  linarith

lemma isLebInt_translate {n : ℕ} (a : Fin n → ℝ) {f : (Fin n → ℝ) → ℝ} (hf : IsLebInt f) :
    IsLebInt (fun y => f (fun t => y t - a t)) := by
  intro ε hε
  obtain ⟨L, hL⟩ := hf ε hε
  let L' : List (ℝ × Box n) := L.map fun p => (p.1, shiftBox a p.2)
  have heval : ∀ y, evalStep L' y = evalStep L (fun t => y t - a t) := by
    intro y
    clear hL hf
    induction L with
    | nil => rfl
    | cons p L ih =>
        simp only [L', evalStep, List.map_cons, List.sum_cons, boxInd_shiftBox] at ih ⊢
        rw [ih]
  refine ⟨L', ?_⟩
  simp_rw [heval]
  rwa [upperInt_translate a (fun y => ENNReal.ofReal |f y - evalStep L y|)]

lemma lebInt_translate {n : ℕ} (a : Fin n → ℝ) {f : (Fin n → ℝ) → ℝ} (hf : IsLebInt f) :
    lebInt (fun y => f (fun t => y t - a t)) = lebInt f := by
  refine lebInt_eq_of_approx (isLebInt_translate a hf) fun ε hε => ?_
  obtain ⟨L, hL⟩ := hf ε hε
  let L' : List (ℝ × Box n) := L.map fun p => (p.1, shiftBox a p.2)
  have heval : ∀ y, evalStep L' y = evalStep L (fun t => y t - a t) := by
    intro y; clear hL hf
    induction L with
    | nil => rfl
    | cons p L ih =>
        simp only [L', evalStep, List.map_cons, List.sum_cons, boxInd_shiftBox] at ih ⊢; rw [ih]
  have hstep : stepInt L' = stepInt L := by
    clear hL hf heval
    induction L with
    | nil => rfl
    | cons p L ih =>
        simp only [L', stepInt, List.map_cons, List.sum_cons, boxVol_shiftBox] at ih ⊢; rw [ih]
  refine ⟨L', ?_, ?_⟩
  · simp_rw [heval]
    rwa [upperInt_translate a (fun y => ENNReal.ofReal |f y - evalStep L y|)]
  · rw [hstep]; exact lebInt_spec hf hε hL

lemma isLebInt_dilate {n : ℕ} {s : ℝ} (hs : 0 < s) {f : (Fin n → ℝ) → ℝ} (hf : IsLebInt f) :
    IsLebInt (fun y => f (fun t => s * y t)) := by
  intro ε hε
  have hsn : 0 < s ^ n := pow_pos hs n
  obtain ⟨L, hL⟩ := hf (ε * s ^ n) (mul_pos hε hsn)
  let L' : List (ℝ × Box n) := L.map fun p => (p.1, dilateBox (inv_pos.mpr hs) p.2)
  have heval : ∀ y, evalStep L' y = evalStep L (fun t => s * y t) := by
    intro y; clear hL hf
    induction L with
    | nil => rfl
    | cons p L ih =>
        simp only [L', evalStep, List.map_cons, List.sum_cons, boxInd_dilateBox, inv_inv] at ih ⊢
        rw [ih]
  refine ⟨L', ?_⟩
  simp_rw [heval]
  rw [upperInt_dilate hs (fun y => ENNReal.ofReal |f y - evalStep L y|)]
  have hpos : 0 < (s⁻¹) ^ n := pow_pos (inv_pos.mpr hs) n
  calc ENNReal.ofReal ((s⁻¹) ^ n) * upperInt (fun y => ENNReal.ofReal |f y - evalStep L y|)
      < ENNReal.ofReal ((s⁻¹) ^ n) * ENNReal.ofReal (ε * s ^ n) :=
        ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top hL
    _ = ENNReal.ofReal ((s⁻¹) ^ n * (ε * s ^ n)) := (ENNReal.ofReal_mul hpos.le).symm
    _ = ENNReal.ofReal ε := by
        congr 1; rw [inv_pow, mul_left_comm, inv_mul_cancel₀ hsn.ne', mul_one]

lemma lebInt_dilate {n : ℕ} {s : ℝ} (hs : 0 < s) {f : (Fin n → ℝ) → ℝ} (hf : IsLebInt f) :
    lebInt (fun y => f (fun t => s * y t)) = (s⁻¹) ^ n * lebInt f := by
  have hsn : 0 < s ^ n := pow_pos hs n
  have hpos : 0 < (s⁻¹) ^ n := pow_pos (inv_pos.mpr hs) n
  refine lebInt_eq_of_approx (isLebInt_dilate hs hf) fun ε hε => ?_
  obtain ⟨L, hL⟩ := hf (ε * s ^ n) (mul_pos hε hsn)
  let L' : List (ℝ × Box n) := L.map fun p => (p.1, dilateBox (inv_pos.mpr hs) p.2)
  have heval : ∀ y, evalStep L' y = evalStep L (fun t => s * y t) := by
    intro y; clear hL hf
    induction L with
    | nil => rfl
    | cons p L ih =>
        simp only [L', evalStep, List.map_cons, List.sum_cons, boxInd_dilateBox, inv_inv] at ih ⊢
        rw [ih]
  have hstep : stepInt L' = (s⁻¹) ^ n * stepInt L := by
    clear hL hf heval
    induction L with
    | nil => simp [L', stepInt]
    | cons p L ih =>
        simp only [L', stepInt, List.map_cons, List.sum_cons, boxVol_dilateBox] at ih ⊢
        rw [ih]; ring
  refine ⟨L', ?_, ?_⟩
  · simp_rw [heval]
    rw [upperInt_dilate hs (fun y => ENNReal.ofReal |f y - evalStep L y|)]
    calc ENNReal.ofReal ((s⁻¹) ^ n) * upperInt (fun y => ENNReal.ofReal |f y - evalStep L y|)
        < ENNReal.ofReal ((s⁻¹) ^ n) * ENNReal.ofReal (ε * s ^ n) :=
          ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top hL
      _ = ENNReal.ofReal ((s⁻¹) ^ n * (ε * s ^ n)) := (ENNReal.ofReal_mul hpos.le).symm
      _ = ENNReal.ofReal ε := by
          congr 1; rw [inv_pow, mul_left_comm, inv_mul_cancel₀ hsn.ne', mul_one]
  · rw [hstep, ← mul_sub, abs_mul, abs_of_pos hpos]
    have h1 := lebInt_spec hf (mul_pos hε hsn) hL
    calc (s⁻¹) ^ n * |lebInt f - stepInt L| ≤ (s⁻¹) ^ n * (ε * s ^ n) :=
          mul_le_mul_of_nonneg_left h1 hpos.le
      _ = ε := by rw [inv_pow, mul_left_comm, inv_mul_cancel₀ hsn.ne', mul_one]

/-- 1D Daniell–Lebesgue integrability wrapper. -/
def IsLebInt1 (f : ℝ → ℝ) : Prop := IsLebInt (fun y : Fin 1 → ℝ => f (y 0))

/-- 1D Daniell–Lebesgue integral wrapper. -/
noncomputable def lebInt1 (f : ℝ → ℝ) : ℝ := lebInt (fun y : Fin 1 → ℝ => f (y 0))

lemma isLebInt1_box1 {a b : ℝ} (hab : a ≤ b) : IsLebInt1 (box1 a b) := by
  let B : Box 1 := ⟨fun _ => a, fun _ => b, fun _ => hab⟩
  refine isLebInt_congr (isLebInt_step [(1, B)]) fun y => ?_
  simp [evalStep, boxInd, B]

lemma lebInt1_box1 {a b : ℝ} (hab : a ≤ b) : lebInt1 (box1 a b) = b - a := by
  let B : Box 1 := ⟨fun _ => a, fun _ => b, fun _ => hab⟩
  have heq : lebInt1 (box1 a b) = lebInt (evalStep [(1, B)]) :=
    lebInt_congr fun y => by simp [evalStep, boxInd, B]
  rw [heq, lebInt_step]
  simp [stepInt, boxVol, B]

lemma isLebInt1_add {f g : ℝ → ℝ} (hf : IsLebInt1 f) (hg : IsLebInt1 g) :
    IsLebInt1 (fun x => f x + g x) := isLebInt_add hf hg

lemma lebInt1_add {f g : ℝ → ℝ} (hf : IsLebInt1 f) (hg : IsLebInt1 g) :
    lebInt1 (fun x => f x + g x) = lebInt1 f + lebInt1 g := lebInt_add hf hg

lemma isLebInt1_sub {f g : ℝ → ℝ} (hf : IsLebInt1 f) (hg : IsLebInt1 g) :
    IsLebInt1 (fun x => f x - g x) := isLebInt_sub hf hg

lemma lebInt1_sub {f g : ℝ → ℝ} (hf : IsLebInt1 f) (hg : IsLebInt1 g) :
    lebInt1 (fun x => f x - g x) = lebInt1 f - lebInt1 g := lebInt_sub hf hg

lemma isLebInt1_smul (c : ℝ) {f : ℝ → ℝ} (hf : IsLebInt1 f) :
    IsLebInt1 (fun x => c * f x) := isLebInt_smul c hf

lemma lebInt1_smul (c : ℝ) {f : ℝ → ℝ} (hf : IsLebInt1 f) :
    lebInt1 (fun x => c * f x) = c * lebInt1 f := lebInt_smul c hf

lemma lebInt1_mono {f g : ℝ → ℝ} (hf : IsLebInt1 f) (hg : IsLebInt1 g) (hle : ∀ x, f x ≤ g x) :
    lebInt1 f ≤ lebInt1 g := lebInt_mono hf hg fun y => hle (y 0)

lemma isLebInt1_translate (a : ℝ) {f : ℝ → ℝ} (hf : IsLebInt1 f) :
    IsLebInt1 (fun x => f (x - a)) := isLebInt_translate (fun _ => a) hf

lemma lebInt1_translate (a : ℝ) {f : ℝ → ℝ} (hf : IsLebInt1 f) :
    lebInt1 (fun x => f (x - a)) = lebInt1 f := lebInt_translate (fun _ => a) hf

lemma isLebInt1_dilate {s : ℝ} (hs : 0 < s) {f : ℝ → ℝ} (hf : IsLebInt1 f) :
    IsLebInt1 (fun x => f (s * x)) := isLebInt_dilate hs hf

lemma lebInt1_dilate {s : ℝ} (hs : 0 < s) {f : ℝ → ℝ} (hf : IsLebInt1 f) :
    lebInt1 (fun x => f (s * x)) = s⁻¹ * lebInt1 f := by
  simpa [lebInt1] using lebInt_dilate hs hf

lemma isLebInt1_neg_box (B : Box 1) :
    upperInt (fun y : Fin 1 → ℝ =>
      ENNReal.ofReal |boxInd B (-y) -
      boxInd ⟨fun _ => -B.hi 0, fun _ => -B.lo 0, fun _ => neg_le_neg (B.le 0)⟩ y|) = 0 := by
  refine le_antisymm ?_ zero_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  rw [zero_add]
  let η : ℝ := (ε : ℝ) / 2
  have hη : 0 < η := half_pos hε
  let B₁ : Box 1 := ⟨fun _ => -B.lo 0, fun _ => -B.lo 0 + η, fun _ => by linarith⟩
  let B₂ : Box 1 := ⟨fun _ => -B.hi 0, fun _ => -B.hi 0 + η, fun _ => by linarith⟩
  let Bneg : Box 1 := ⟨fun _ => -B.hi 0, fun _ => -B.lo 0, fun _ => neg_le_neg (B.le 0)⟩
  have hpt : ∀ y : Fin 1 → ℝ,
      ENNReal.ofReal |boxInd B (-y) - boxInd Bneg y| ≤
        ENNReal.ofReal (1 * boxInd B₁ y) + ENNReal.ofReal (1 * boxInd B₂ y) := by
    intro y
    rw [← ENNReal.ofReal_add (by simp [boxInd_nonneg]) (by simp [boxInd_nonneg])]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [one_mul, boxInd, Fin.prod_univ_one, box1, B₁, B₂, Bneg, Pi.neg_apply]
    by_cases h1 : y 0 = -B.lo 0
    · simp only [h1]
      have hbox1 : (if -B.lo 0 ≤ -B.lo 0 ∧ -B.lo 0 < -B.lo 0 + η then (1 : ℝ) else 0) = 1 :=
        ite_eq_left ⟨le_rfl, by linarith⟩
      have h2 : 0 ≤ (if -B.hi 0 ≤ -B.lo 0 ∧ -B.lo 0 < -B.hi 0 + η then (1 : ℝ) else 0) := by
        split_ifs <;> norm_num
      have h3 : |(if B.lo 0 ≤ - -B.lo 0 ∧ - -B.lo 0 < B.hi 0 then (1 : ℝ) else 0) -
          (if -B.hi 0 ≤ -B.lo 0 ∧ -B.lo 0 < -B.lo 0 then 1 else 0)| ≤ 1 := by
        split_ifs <;> norm_num
      linarith
    · by_cases h2 : y 0 = -B.hi 0
      · simp only [h2]
        have hbox2 : (if -B.hi 0 ≤ -B.hi 0 ∧ -B.hi 0 < -B.hi 0 + η then (1 : ℝ) else 0) = 1 :=
          ite_eq_left ⟨le_rfl, by linarith⟩
        have h3 : 0 ≤ (if -B.lo 0 ≤ -B.hi 0 ∧ -B.hi 0 < -B.lo 0 + η then (1 : ℝ) else 0) := by
          split_ifs <;> norm_num
        have h4 : |(if B.lo 0 ≤ - -B.hi 0 ∧ - -B.hi 0 < B.hi 0 then (1 : ℝ) else 0) -
            (if -B.hi 0 ≤ -B.hi 0 ∧ -B.hi 0 < -B.lo 0 then 1 else 0)| ≤ 1 := by
          split_ifs <;> norm_num
        linarith
      · have hiff : (B.lo 0 ≤ -y 0 ∧ -y 0 < B.hi 0) ↔ (-B.hi 0 ≤ y 0 ∧ y 0 < -B.lo 0) := by
          constructor
          · rintro ⟨ha, hb⟩
            exact ⟨by linarith, lt_of_le_of_ne (by linarith) h1⟩
          · rintro ⟨ha, hb⟩
            exact ⟨by linarith, lt_of_le_of_ne (by linarith) (fun heq => h2 (by linarith))⟩
        have hdiff0 : (if B.lo 0 ≤ -y 0 ∧ -y 0 < B.hi 0 then (1 : ℝ) else 0) -
            (if -B.hi 0 ≤ y 0 ∧ y 0 < -B.lo 0 then 1 else 0) = 0 := by
          by_cases hc : B.lo 0 ≤ -y 0 ∧ -y 0 < B.hi 0
          · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc), sub_self]
          · rw [ite_eq_right hc, ite_eq_right (mt hiff.mpr hc), sub_self]
        rw [hdiff0, abs_zero]
        have ha : 0 ≤ (if -B.lo 0 ≤ y 0 ∧ y 0 < -B.lo 0 + η then (1 : ℝ) else 0) := by
          split_ifs <;> norm_num
        have hb : 0 ≤ (if -B.hi 0 ≤ y 0 ∧ y 0 < -B.hi 0 + η then (1 : ℝ) else 0) := by
          split_ifs <;> norm_num
        linarith
  calc upperInt (fun y : Fin 1 → ℝ => ENNReal.ofReal |boxInd B (-y) - boxInd Bneg y|)
      ≤ upperInt (fun y => ENNReal.ofReal (1 * boxInd B₁ y)) +
        upperInt (fun y => ENNReal.ofReal (1 * boxInd B₂ y)) :=
        le_trans (upperInt_mono hpt) (upperInt_add_le _ _)
    _ ≤ ENNReal.ofReal (1 * boxVol B₁) + ENNReal.ofReal (1 * boxVol B₂) :=
        add_le_add (upperInt_boxInd_le zero_le_one B₁) (upperInt_boxInd_le zero_le_one B₂)
    _ = (ε : ℝ≥0∞) := by
        have hv1 : 1 * boxVol B₁ = η := by simp [boxVol, B₁]
        have hv2 : 1 * boxVol B₂ = η := by simp [boxVol, B₂]
        rw [hv1, hv2, ← ENNReal.ofReal_add hη.le hη.le]
        have h2η : η + η = (ε : ℝ) := by dsimp only [η]; ring
        rw [h2η, ENNReal.ofReal_coe_nnreal]

/-- Negated 1D box list `[-hi, -lo)` preserving elementary step integral. -/
def negStep1 (L : List (ℝ × Box 1)) : List (ℝ × Box 1) :=
  L.map fun p => (p.1, ⟨fun _ => -p.2.hi 0, fun _ => -p.2.lo 0, fun _ => neg_le_neg (p.2.le 0)⟩)

lemma stepInt_negStep1 (L : List (ℝ × Box 1)) : stepInt (negStep1 L) = stepInt L := by
  induction L with
  | nil => rfl
  | cons p L ih =>
      simp only [negStep1, stepInt, List.map_cons, List.sum_cons, boxVol, Fin.prod_univ_one] at ih ⊢
      rw [ih]; ring


end DaniellLebesgue
end SolveAll.TuckerManifoldIntrinsicCRLB

end

end Papers.tucker_crlb
