module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Complete Unconditional Resolution of Marcus's Block-Permanent Conjecture at
Order Six via a Three-Channel Multi-Bend Walled-Brauer Decomposition and Exact Rational LDL^T
Certificates",
Hexagon 2612.01617v1 (2026), https://hexagonmath.org/2612.01617v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/marcus-m6k2-all-rank-lean/tree/a6dce2be715c915219d20857f9a04a78dfa0332c
-/

public import Papers.marcus_m6k2_all_rank.LDLtCore
public import Papers.marcus_m6k2_all_rank.LDLtBatches.Ch51_0
public import Papers.marcus_m6k2_all_rank.LDLtBatches.Ch51_1
public import Papers.marcus_m6k2_all_rank.LDLtBatches.Ch51_2
public import Papers.marcus_m6k2_all_rank.LDLtBatches.Ch42_0
public import Papers.marcus_m6k2_all_rank.LDLtBatches.Ch42_1
public import Papers.marcus_m6k2_all_rank.LDLtBatches.Ch42_2
public import Papers.marcus_m6k2_all_rank.LDLtBatches.Ch42_3
public import Papers.marcus_m6k2_all_rank.LDLtBatches.Ch42_4
public import Papers.marcus_m6k2_all_rank.LDLtBatches.Ch42_5
public import Papers.marcus_m6k2_all_rank.LDLtBatches.Ch33_0
public import Papers.marcus_m6k2_all_rank.LDLtBatches.Ch33_1
public import Papers.marcus_m6k2_all_rank.LDLtBatches.Ch33_2
public import Papers.marcus_m6k2_all_rank.LDLtBatches.Ch33_3


/-!
# LDLtCertificates
-/
namespace Papers.marcus_m6k2_all_rank

@[expose] public section

/-
# Exact Kernel-Verified Pivoted LDLᵀ Certificates for ALL 858 Irreducible Blocks (Marcus m = 6, k =
2)

Aggregates all 13 parallel pure-kernel batch modules across the three Pieri-exact all-rank channels:
- Channel `(5+1*)`: `U(2) × U(5)` — `192` blocks (`139` PD rank `435`, `53` zero nullity `83`, Weyl
dim `604,128`)
- Channel `(4+2*)`: `U(4) × U(4)` — `382` blocks (`249` PD rank `833`, `133` zero nullity `188`,
Weyl dim `4,523,805`)
- Channel `(3+3*)`: `U(6) × U(3)` — `284` blocks (`197` PD rank `503`, `87` zero nullity `105`, Weyl
dim `28,716,765`)
- **TOTAL:** `858` blocks (`585/585` active strictly PD over `ℂ`, `273/273` exact zero matching
  `∑ (μ_S)_i⁻ = -2B`, total Weyl dimension `33,844,698`).
-/


open scoped ComplexOrder

namespace Marcus62

private lemma totalWeylDim_append (a b : List BlockSpec) :
    totalWeylDim (a ++ b) = totalWeylDim a + totalWeylDim b := by
  simp [totalWeylDim, List.map_append, List.sum_append]

/-- All `192` highest-weight `U(2) × U(5)` blocks for channel `(51)`. -/
def hwBlocks51 : List BlockSpec :=
  blocksCh510 ++ blocksCh511 ++ blocksCh512

theorem hwBlocks51_all_verified : hwBlocks51.all (checkBlock 2 5 (-2)) = true := by
  simp only [hwBlocks51, List.all_append, blocks_Ch51_0_verified, blocks_Ch51_1_verified,
    blocks_Ch51_2_verified, Bool.and_self]

theorem hwBlocks51_summary_counts :
    hwBlocks51.length = 192 ∧
    (hwBlocks51.map BlockSpec.mult).sum = 518 ∧
    (hwBlocks51.filter (fun b => b.scale != 0)).length = 139 ∧
    ((hwBlocks51.filter (fun b => b.scale != 0)).map BlockSpec.mult).sum = 435 ∧
    (hwBlocks51.filter (fun b => b.scale == 0)).length = 53 ∧
    ((hwBlocks51.filter (fun b => b.scale == 0)).map BlockSpec.mult).sum = 83 ∧
    totalWeylDim hwBlocks51 = 604128 := by
  obtain ⟨hL0, hM0, hA0, hAM0, hZ0, hZM0, hW0⟩ := blocks_Ch51_0_stats
  obtain ⟨hL1, hM1, hA1, hAM1, hZ1, hZM1, hW1⟩ := blocks_Ch51_1_stats
  obtain ⟨hL2, hM2, hA2, hAM2, hZ2, hZM2, hW2⟩ := blocks_Ch51_2_stats
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hwBlocks51, List.length_append, hL0, hL1, hL2]
  · simp only [hwBlocks51, List.map_append, List.sum_append, hM0, hM1, hM2]
  · simp only [hwBlocks51, List.filter_append, List.length_append, hA0, hA1, hA2]
  · simp only [hwBlocks51, List.filter_append, List.map_append, List.sum_append, hAM0, hAM1, hAM2]
  · simp only [hwBlocks51, List.filter_append, List.length_append, hZ0, hZ1, hZ2]
  · simp only [hwBlocks51, List.filter_append, List.map_append, List.sum_append, hZM0, hZM1, hZM2]
  · simp only [hwBlocks51, totalWeylDim_append, hW0, hW1, hW2]

theorem hwBlocks51_weyl_dim_sum : totalWeylDim hwBlocks51 = 604128 :=
  hwBlocks51_summary_counts.2.2.2.2.2.2

theorem hwBlocks51_all_active_posDef :
    ∀ b ∈ hwBlocks51, b.scale ≠ 0 → b.complexMat.PosDef ∧ (-2 : ℤ) < b.negWeightSum := by
  intro b hb hne
  have hchk := List.all_eq_true.mp hwBlocks51_all_verified b hb
  have h := checkBlock_sound_active hchk hne
  exact ⟨h.1, h.2.2⟩

theorem hwBlocks51_all_zero_eq_zero :
    ∀ b ∈ hwBlocks51, b.scale = 0 → b.complexMat = 0 ∧ b.negWeightSum = -2 := by
  intro b hb h0
  have hchk := List.all_eq_true.mp hwBlocks51_all_verified b hb
  have h := checkBlock_sound_zero hchk h0
  exact ⟨h.1, h.2.2⟩

theorem hwBlocks51_all_psd :
    ∀ b ∈ hwBlocks51, b.complexMat.PosSemidef := by
  intro b hb
  have hchk := List.all_eq_true.mp hwBlocks51_all_verified b hb
  by_cases h0 : b.scale = 0
  · exact (checkBlock_sound_zero hchk h0).2.1
  · exact (checkBlock_sound_active hchk h0).2.1

theorem hwBlocks51_zero_iff_kernel :
    ∀ b ∈ hwBlocks51, b.scale = 0 ↔ b.negWeightSum = -2 := by
  intro b hb
  constructor
  · intro h0; exact (hwBlocks51_all_zero_eq_zero b hb h0).2
  · intro hneg
    by_contra hne
    have hgt := (hwBlocks51_all_active_posDef b hb hne).2
    omega

/-- All `382` highest-weight `U(4) × U(4)` blocks for channel `(42)`. -/
def hwBlocks42 : List BlockSpec :=
  blocksCh420 ++ blocksCh421 ++ blocksCh422 ++ blocksCh423 ++ blocksCh424 ++ blocksCh425

theorem hwBlocks42_all_verified : hwBlocks42.all (checkBlock 4 4 (-4)) = true := by
  simp only [hwBlocks42, List.all_append, blocks_Ch42_0_verified, blocks_Ch42_1_verified,
    blocks_Ch42_2_verified, blocks_Ch42_3_verified, blocks_Ch42_4_verified, blocks_Ch42_5_verified,
    Bool.and_self]

theorem hwBlocks42_summary_counts :
    hwBlocks42.length = 382 ∧
    (hwBlocks42.map BlockSpec.mult).sum = 1021 ∧
    (hwBlocks42.filter (fun b => b.scale != 0)).length = 249 ∧
    ((hwBlocks42.filter (fun b => b.scale != 0)).map BlockSpec.mult).sum = 833 ∧
    (hwBlocks42.filter (fun b => b.scale == 0)).length = 133 ∧
    ((hwBlocks42.filter (fun b => b.scale == 0)).map BlockSpec.mult).sum = 188 ∧
    totalWeylDim hwBlocks42 = 4523805 := by
  obtain ⟨hL0, hM0, hA0, hAM0, hZ0, hZM0, hW0⟩ := blocks_Ch42_0_stats
  obtain ⟨hL1, hM1, hA1, hAM1, hZ1, hZM1, hW1⟩ := blocks_Ch42_1_stats
  obtain ⟨hL2, hM2, hA2, hAM2, hZ2, hZM2, hW2⟩ := blocks_Ch42_2_stats
  obtain ⟨hL3, hM3, hA3, hAM3, hZ3, hZM3, hW3⟩ := blocks_Ch42_3_stats
  obtain ⟨hL4, hM4, hA4, hAM4, hZ4, hZM4, hW4⟩ := blocks_Ch42_4_stats
  obtain ⟨hL5, hM5, hA5, hAM5, hZ5, hZM5, hW5⟩ := blocks_Ch42_5_stats
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hwBlocks42, List.length_append, hL0, hL1, hL2, hL3, hL4, hL5]
  · simp only [hwBlocks42, List.map_append, List.sum_append, hM0, hM1, hM2, hM3, hM4, hM5]
  · simp only [hwBlocks42, List.filter_append, List.length_append, hA0, hA1, hA2, hA3, hA4, hA5]
  · simp only [hwBlocks42, List.filter_append, List.map_append, List.sum_append, hAM0, hAM1, hAM2,
    hAM3, hAM4, hAM5]
  · simp only [hwBlocks42, List.filter_append, List.length_append, hZ0, hZ1, hZ2, hZ3, hZ4, hZ5]
  · simp only [hwBlocks42, List.filter_append, List.map_append, List.sum_append, hZM0, hZM1, hZM2,
    hZM3, hZM4, hZM5]
  · simp only [hwBlocks42, totalWeylDim_append, hW0, hW1, hW2, hW3, hW4, hW5]

theorem hwBlocks42_weyl_dim_sum : totalWeylDim hwBlocks42 = 4523805 :=
  hwBlocks42_summary_counts.2.2.2.2.2.2

theorem hwBlocks42_all_active_posDef :
    ∀ b ∈ hwBlocks42, b.scale ≠ 0 → b.complexMat.PosDef ∧ (-4 : ℤ) < b.negWeightSum := by
  intro b hb hne
  have hchk := List.all_eq_true.mp hwBlocks42_all_verified b hb
  have h := checkBlock_sound_active hchk hne
  exact ⟨h.1, h.2.2⟩

theorem hwBlocks42_all_zero_eq_zero :
    ∀ b ∈ hwBlocks42, b.scale = 0 → b.complexMat = 0 ∧ b.negWeightSum = -4 := by
  intro b hb h0
  have hchk := List.all_eq_true.mp hwBlocks42_all_verified b hb
  have h := checkBlock_sound_zero hchk h0
  exact ⟨h.1, h.2.2⟩

theorem hwBlocks42_all_psd :
    ∀ b ∈ hwBlocks42, b.complexMat.PosSemidef := by
  intro b hb
  have hchk := List.all_eq_true.mp hwBlocks42_all_verified b hb
  by_cases h0 : b.scale = 0
  · exact (checkBlock_sound_zero hchk h0).2.1
  · exact (checkBlock_sound_active hchk h0).2.1

theorem hwBlocks42_zero_iff_kernel :
    ∀ b ∈ hwBlocks42, b.scale = 0 ↔ b.negWeightSum = -4 := by
  intro b hb
  constructor
  · intro h0; exact (hwBlocks42_all_zero_eq_zero b hb h0).2
  · intro hneg
    by_contra hne
    have hgt := (hwBlocks42_all_active_posDef b hb hne).2
    omega

/-- All `284` highest-weight `U(6) × U(3)` blocks for channel `(33)`. -/
def hwBlocks33 : List BlockSpec :=
  blocksCh330 ++ blocksCh331 ++ blocksCh332 ++ blocksCh333

theorem hwBlocks33_all_verified : hwBlocks33.all (checkBlock 6 3 (-6)) = true := by
  simp only [hwBlocks33, List.all_append, blocks_Ch33_0_verified, blocks_Ch33_1_verified,
    blocks_Ch33_2_verified, blocks_Ch33_3_verified, Bool.and_self]

theorem hwBlocks33_summary_counts :
    hwBlocks33.length = 284 ∧
    (hwBlocks33.map BlockSpec.mult).sum = 608 ∧
    (hwBlocks33.filter (fun b => b.scale != 0)).length = 197 ∧
    ((hwBlocks33.filter (fun b => b.scale != 0)).map BlockSpec.mult).sum = 503 ∧
    (hwBlocks33.filter (fun b => b.scale == 0)).length = 87 ∧
    ((hwBlocks33.filter (fun b => b.scale == 0)).map BlockSpec.mult).sum = 105 ∧
    totalWeylDim hwBlocks33 = 28716765 := by
  obtain ⟨hL0, hM0, hA0, hAM0, hZ0, hZM0, hW0⟩ := blocks_Ch33_0_stats
  obtain ⟨hL1, hM1, hA1, hAM1, hZ1, hZM1, hW1⟩ := blocks_Ch33_1_stats
  obtain ⟨hL2, hM2, hA2, hAM2, hZ2, hZM2, hW2⟩ := blocks_Ch33_2_stats
  obtain ⟨hL3, hM3, hA3, hAM3, hZ3, hZM3, hW3⟩ := blocks_Ch33_3_stats
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hwBlocks33, List.length_append, hL0, hL1, hL2, hL3]
  · simp only [hwBlocks33, List.map_append, List.sum_append, hM0, hM1, hM2, hM3]
  · simp only [hwBlocks33, List.filter_append, List.length_append, hA0, hA1, hA2, hA3]
  · simp only [hwBlocks33, List.filter_append, List.map_append, List.sum_append, hAM0, hAM1, hAM2,
    hAM3]
  · simp only [hwBlocks33, List.filter_append, List.length_append, hZ0, hZ1, hZ2, hZ3]
  · simp only [hwBlocks33, List.filter_append, List.map_append, List.sum_append, hZM0, hZM1, hZM2,
    hZM3]
  · simp only [hwBlocks33, totalWeylDim_append, hW0, hW1, hW2, hW3]

theorem hwBlocks33_weyl_dim_sum : totalWeylDim hwBlocks33 = 28716765 :=
  hwBlocks33_summary_counts.2.2.2.2.2.2

theorem hwBlocks33_all_active_posDef :
    ∀ b ∈ hwBlocks33, b.scale ≠ 0 → b.complexMat.PosDef ∧ (-6 : ℤ) < b.negWeightSum := by
  intro b hb hne
  have hchk := List.all_eq_true.mp hwBlocks33_all_verified b hb
  have h := checkBlock_sound_active hchk hne
  exact ⟨h.1, h.2.2⟩

theorem hwBlocks33_all_zero_eq_zero :
    ∀ b ∈ hwBlocks33, b.scale = 0 → b.complexMat = 0 ∧ b.negWeightSum = -6 := by
  intro b hb h0
  have hchk := List.all_eq_true.mp hwBlocks33_all_verified b hb
  have h := checkBlock_sound_zero hchk h0
  exact ⟨h.1, h.2.2⟩

theorem hwBlocks33_all_psd :
    ∀ b ∈ hwBlocks33, b.complexMat.PosSemidef := by
  intro b hb
  have hchk := List.all_eq_true.mp hwBlocks33_all_verified b hb
  by_cases h0 : b.scale = 0
  · exact (checkBlock_sound_zero hchk h0).2.1
  · exact (checkBlock_sound_active hchk h0).2.1

theorem hwBlocks33_zero_iff_kernel :
    ∀ b ∈ hwBlocks33, b.scale = 0 ↔ b.negWeightSum = -6 := by
  intro b hb
  constructor
  · intro h0; exact (hwBlocks33_all_zero_eq_zero b hb h0).2
  · intro hneg
    by_contra hne
    have hgt := (hwBlocks33_all_active_posDef b hb hne).2
    omega

/-- Combined summary across ALL `858` irreducible highest-weight blocks (`585` PD, `273` zero, Weyl
    dim `33,844,698`). -/
theorem hwBlocks858_grand_summary :
    hwBlocks51.length + hwBlocks42.length + hwBlocks33.length = 858 ∧
    (hwBlocks51.filter (fun b => b.scale != 0)).length +
      (hwBlocks42.filter (fun b => b.scale != 0)).length +
      (hwBlocks33.filter (fun b => b.scale != 0)).length = 585 ∧
    (hwBlocks51.filter (fun b => b.scale == 0)).length +
      (hwBlocks42.filter (fun b => b.scale == 0)).length +
      (hwBlocks33.filter (fun b => b.scale == 0)).length = 273 ∧
    totalWeylDim hwBlocks51 + totalWeylDim hwBlocks42 + totalWeylDim hwBlocks33 = 33844698 := by
  have h51 := hwBlocks51_summary_counts
  have h42 := hwBlocks42_summary_counts
  have h33 := hwBlocks33_summary_counts
  omega

end Marcus62

end

end Papers.marcus_m6k2_all_rank
