module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Quantitative Borsuk Partitions in Dimensions Six and Eight
via Contact-Point Covariance",
Hexagon 2612.02355v1 (2026), https://hexagonmath.org/2612.02355v1, CC BY 4.0.
Adapted from
https://github.com/SamPetkov/borsuk-d6-d8-lean/tree/ba2728ae552a4087ca613e52076ebb5a2dbf3526
-/

public import Papers.borsuk_d6_d8.NumbersData

/-!
# Section 7 Rational Interval Certificates (Dimension 5)

Exact rational interval bounds for dimension 5.
-/

namespace Papers.borsuk_d6_d8

@[expose] public section

namespace BorsukCov

private theorem interval_5_1 :
    Regime 5 (12000 / 100000) 0 (635170 / 1000000)
      (5648040065076279889493 / 14416964826785385125000)
      (5648040065076279889493 / 28833929653570770250000)
      (965590711 / 12703400000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    Or.inl (by norm_num)⟩ <;> norm_num

/-- Interval 1 in dimension 5. -/
theorem certified_5_1 :
    CertifiedInterval 5 (12000 / 100000) 0 (635170 / 1000000)
      (5648040065076279889493 / 14416964826785385125000)
      (5648040065076279889493 / 28833929653570770250000)
      (965590711 / 12703400000) := by
  refine ⟨interval_5_1, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [minCornerSlack, minCapSlack, cornerSlack, capSlack, sweepCut, max_def]

private theorem interval_5_2 :
    Regime 5 (12000 / 100000) (635170 / 1000000) (635220 / 1000000)
      (1879340452160868757041 / 4800926650656194750000)
      (1879340452160868757041 / 9601853301312389500000)
      (241238879 / 3176100000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    Or.inr (by norm_num [max_def])⟩ <;> norm_num

/-- Interval 2 in dimension 5. -/
theorem certified_5_2 :
    CertifiedInterval 5 (12000 / 100000) (635170 / 1000000) (635220 / 1000000)
      (1879340452160868757041 / 4800926650656194750000)
      (1879340452160868757041 / 9601853301312389500000)
      (241238879 / 3176100000) := by
  refine ⟨interval_5_2, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [minCornerSlack, minCapSlack, cornerSlack, capSlack, sweepCut, max_def]

private theorem interval_5_3 :
    Regime 5 (12000 / 100000) (635220 / 1000000) (635320 / 1000000)
      (702249469410193185901 / 1796804639876580625000)
      (702249469410193185901 / 3593609279753161250000)
      (60230311 / 794150000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    Or.inr (by norm_num [max_def])⟩ <;> norm_num

/-- Interval 3 in dimension 5. -/
theorem certified_5_3 :
    CertifiedInterval 5 (12000 / 100000) (635220 / 1000000) (635320 / 1000000)
      (702249469410193185901 / 1796804639876580625000)
      (702249469410193185901 / 3593609279753161250000)
      (60230311 / 794150000) := by
  refine ⟨interval_5_3, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [minCornerSlack, minCapSlack, cornerSlack, capSlack, sweepCut, max_def]

private theorem interval_5_4 :
    Regime 5 (12000 / 100000) (635320 / 1000000) (635520 / 1000000)
      (1815752570359898374 / 4660761453944890625)
      (907876285179949187 / 4660761453944890625)
      (1877233 / 24825000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    Or.inr (by norm_num [max_def])⟩ <;> norm_num

/-- Interval 4 in dimension 5. -/
theorem certified_5_4 :
    CertifiedInterval 5 (12000 / 100000) (635320 / 1000000) (635520 / 1000000)
      (1815752570359898374 / 4660761453944890625)
      (907876285179949187 / 4660761453944890625)
      (1877233 / 24825000) := by
  refine ⟨interval_5_4, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [minCornerSlack, minCapSlack, cornerSlack, capSlack, sweepCut, max_def]

private theorem interval_5_5 :
    Regime 5 (12000 / 100000) (635520 / 1000000) (635920 / 1000000)
      (85908971656362089087 / 221955231078412062500)
      (85908971656362089087 / 443910462156824125000)
      (14938399 / 198725000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    Or.inr (by norm_num [max_def])⟩ <;> norm_num

/-- Interval 5 in dimension 5. -/
theorem certified_5_5 :
    CertifiedInterval 5 (12000 / 100000) (635520 / 1000000) (635920 / 1000000)
      (85908971656362089087 / 221955231078412062500)
      (85908971656362089087 / 443910462156824125000)
      (14938399 / 198725000) := by
  refine ⟨interval_5_5, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [minCornerSlack, minCapSlack, cornerSlack, capSlack, sweepCut, max_def]

private theorem interval_5_6 :
    Regime 5 (12000 / 100000) (635920 / 1000000) (636720 / 1000000)
      (27808874410541876519 / 72819875713616187500)
      (27808874410541876519 / 145639751427232375000)
      (14779319 / 198975000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    Or.inr (by norm_num [max_def])⟩ <;> norm_num

/-- Interval 6 in dimension 5. -/
theorem certified_5_6 :
    CertifiedInterval 5 (12000 / 100000) (635920 / 1000000) (636720 / 1000000)
      (27808874410541876519 / 72819875713616187500)
      (27808874410541876519 / 145639751427232375000)
      (14779319 / 198975000) := by
  refine ⟨interval_5_6, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [minCornerSlack, minCapSlack, cornerSlack, capSlack, sweepCut, max_def]

private theorem interval_5_7 :
    Regime 5 (12000 / 100000) (636720 / 1000000) (638320 / 1000000)
      (78510384525041354297 / 211577087963809062500)
      (78510384525041354297 / 423154175927618125000)
      (14460559 / 199475000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    Or.inr (by norm_num [max_def])⟩ <;> norm_num

/-- Interval 7 in dimension 5. -/
theorem certified_5_7 :
    CertifiedInterval 5 (12000 / 100000) (636720 / 1000000) (638320 / 1000000)
      (78510384525041354297 / 211577087963809062500)
      (78510384525041354297 / 423154175927618125000)
      (14460559 / 199475000) := by
  refine ⟨interval_5_7, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [minCornerSlack, minCapSlack, cornerSlack, capSlack, sweepCut, max_def]

private theorem interval_5_8 :
    Regime 5 (12000 / 100000) (638320 / 1000000) (641520 / 1000000)
      (22958958804903043659 / 66083657522826687500)
      (22958958804903043659 / 132167315045653375000)
      (13820639 / 200475000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    Or.inr (by norm_num [max_def])⟩ <;> norm_num

/-- Interval 8 in dimension 5. -/
theorem certified_5_8 :
    CertifiedInterval 5 (12000 / 100000) (638320 / 1000000) (641520 / 1000000)
      (22958958804903043659 / 66083657522826687500)
      (22958958804903043659 / 132167315045653375000)
      (13820639 / 200475000) := by
  refine ⟨interval_5_8, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [minCornerSlack, minCapSlack, cornerSlack, capSlack, sweepCut, max_def]

private theorem interval_5_9 :
    Regime 5 (12000 / 100000) (641520 / 1000000) (645498 / 1000000)
      (40628526078531135515379 / 129442209583044405812500)
      (40628526078531135515379 / 258884419166088811625000)
      (20833082999 / 322749000000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    Or.inr (by norm_num [max_def])⟩ <;> norm_num

/-- Interval 9 in dimension 5. -/
theorem certified_5_9 :
    CertifiedInterval 5 (12000 / 100000) (641520 / 1000000) (645498 / 1000000)
      (40628526078531135515379 / 129442209583044405812500)
      (40628526078531135515379 / 258884419166088811625000)
      (20833082999 / 322749000000) := by
  refine ⟨interval_5_9, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [minCornerSlack, minCapSlack, cornerSlack, capSlack, sweepCut, max_def]

/-- The last interval straddles the squared Jung radius in dimension 5. -/
theorem jung_bracket_5 :
    ((641520 : ℝ) / 1000000) ^ 2 < (5 : ℝ) / (2 * (5 + 1)) ∧
    (5 : ℝ) / (2 * (5 + 1)) ≤ ((645498 : ℝ) / 1000000) ^ 2 := by
  norm_num

/-- The 9 intervals in dimension 5 cover the Jung range. -/
theorem sweep5 : Sweep 5 (12000 / 100000) := by
  intro r h0 hJ
  by_cases h1 : r ≤ 635170 / 1000000
  · exact ⟨_, _, _, _, _, h0, h1, certified_5_1.regime⟩
  by_cases h2 : r ≤ 635220 / 1000000
  · exact ⟨_, _, _, _, _, (le_of_not_ge h1), h2, certified_5_2.regime⟩
  by_cases h3 : r ≤ 635320 / 1000000
  · exact ⟨_, _, _, _, _, (le_of_not_ge h2), h3, certified_5_3.regime⟩
  by_cases h4 : r ≤ 635520 / 1000000
  · exact ⟨_, _, _, _, _, (le_of_not_ge h3), h4, certified_5_4.regime⟩
  by_cases h5 : r ≤ 635920 / 1000000
  · exact ⟨_, _, _, _, _, (le_of_not_ge h4), h5, certified_5_5.regime⟩
  by_cases h6 : r ≤ 636720 / 1000000
  · exact ⟨_, _, _, _, _, (le_of_not_ge h5), h6, certified_5_6.regime⟩
  by_cases h7 : r ≤ 638320 / 1000000
  · exact ⟨_, _, _, _, _, (le_of_not_ge h6), h7, certified_5_7.regime⟩
  by_cases h8 : r ≤ 641520 / 1000000
  · exact ⟨_, _, _, _, _, (le_of_not_ge h7), h8, certified_5_8.regime⟩
  have h9 : r ≤ 645498 / 1000000 := by
    apply (sq_le_sq₀ h0 (by norm_num : (0 : ℝ) ≤ 645498 / 1000000)).mp
    exact hJ.trans (by norm_num)
  exact ⟨_, _, _, _, _, (le_of_not_ge h8), h9, certified_5_9.regime⟩

end BorsukCov

end

end Papers.borsuk_d6_d8
