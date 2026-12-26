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
# Section 7 Rational Interval Certificates (Dimension 9)

Exact rational interval bounds for dimension 9.
-/

namespace Papers.borsuk_d6_d8

@[expose] public section

namespace BorsukCov

private theorem interval_9_1 :
    Regime 9 (5594 / 100000) 0 (667200 / 1000000)
      (24988365928389 / 56543722117675)
      (24988365928389 / 113087444235350)
      (42847 / 1042500) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    Or.inl (by norm_num)⟩ <;> norm_num

/-- Interval 1 in dimension 9. -/
theorem certified_9_1 :
    CertifiedInterval 9 (5594 / 100000) 0 (667200 / 1000000)
      (24988365928389 / 56543722117675)
      (24988365928389 / 113087444235350)
      (42847 / 1042500) := by
  refine ⟨interval_9_1, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [minCornerSlack, minCapSlack, cornerSlack, capSlack, sweepCut, max_def]

private theorem interval_9_2 :
    Regime 9 (5594 / 100000) (667200 / 1000000) (667250 / 1000000)
      (637742192936984 / 1444677142709125)
      (318871096468492 / 1444677142709125)
      (876439 / 21352000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    Or.inr (by norm_num [max_def])⟩ <;> norm_num

/-- Interval 2 in dimension 9. -/
theorem certified_9_2 :
    CertifiedInterval 9 (5594 / 100000) (667200 / 1000000) (667250 / 1000000)
      (637742192936984 / 1444677142709125)
      (318871096468492 / 1444677142709125)
      (876439 / 21352000) := by
  refine ⟨interval_9_2, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [minCornerSlack, minCapSlack, cornerSlack, capSlack, sweepCut, max_def]

private theorem interval_9_3 :
    Regime 9 (5594 / 100000) (667250 / 1000000) (667350 / 1000000)
      (633828020699904363 / 1439002903297825000)
      (633828020699904363 / 2878005806595650000)
      (21857591 / 533880000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    Or.inr (by norm_num [max_def])⟩ <;> norm_num

/-- Interval 3 in dimension 9. -/
theorem certified_9_3 :
    CertifiedInterval 9 (5594 / 100000) (667250 / 1000000) (667350 / 1000000)
      (633828020699904363 / 1439002903297825000)
      (633828020699904363 / 2878005806595650000)
      (21857591 / 533880000) := by
  refine ⟨interval_9_3, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [minCornerSlack, minCapSlack, cornerSlack, capSlack, sweepCut, max_def]

private theorem interval_9_4 :
    Regime 9 (5594 / 100000) (667350 / 1000000) (667550 / 1000000)
      (792433942908647 / 1807208401619500)
      (792433942908647 / 3614416803239000)
      (21750799 / 534040000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    Or.inr (by norm_num [max_def])⟩ <;> norm_num

/-- Interval 4 in dimension 9. -/
theorem certified_9_4 :
    CertifiedInterval 9 (5594 / 100000) (667350 / 1000000) (667550 / 1000000)
      (792433942908647 / 1807208401619500)
      (792433942908647 / 3614416803239000)
      (21750799 / 534040000) := by
  refine ⟨interval_9_4, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [minCornerSlack, minCapSlack, cornerSlack, capSlack, sweepCut, max_def]

private theorem interval_9_5 :
    Regime 9 (5594 / 100000) (667550 / 1000000) (667950 / 1000000)
      (30525259500395193 / 70261956794500250)
      (30525259500395193 / 140523913589000500)
      (21537119 / 534360000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    Or.inr (by norm_num [max_def])⟩ <;> norm_num

/-- Interval 5 in dimension 9. -/
theorem certified_9_5 :
    CertifiedInterval 9 (5594 / 100000) (667550 / 1000000) (667950 / 1000000)
      (30525259500395193 / 70261956794500250)
      (30525259500395193 / 140523913589000500)
      (21537119 / 534360000) := by
  refine ⟨interval_9_5, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [minCornerSlack, minCapSlack, cornerSlack, capSlack, sweepCut, max_def]

private theorem interval_9_6 :
    Regime 9 (5594 / 100000) (667950 / 1000000) (668750 / 1000000)
      (37109948543 / 87102316285)
      (37109948543 / 174204632570)
      (1351 / 34240) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    Or.inr (by norm_num [max_def])⟩ <;> norm_num

/-- Interval 6 in dimension 9. -/
theorem certified_9_6 :
    CertifiedInterval 9 (5594 / 100000) (667950 / 1000000) (668750 / 1000000)
      (37109948543 / 87102316285)
      (37109948543 / 174204632570)
      (1351 / 34240) := by
  refine ⟨interval_9_6, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [minCornerSlack, minCapSlack, cornerSlack, capSlack, sweepCut, max_def]

private theorem interval_9_7 :
    Regime 9 (5594 / 100000) (668750 / 1000000) (670350 / 1000000)
      (65003174409673356 / 159379567795840625)
      (32501587204836678 / 159379567795840625)
      (20252351 / 536280000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    Or.inr (by norm_num [max_def])⟩ <;> norm_num

/-- Interval 7 in dimension 9. -/
theorem certified_9_7 :
    CertifiedInterval 9 (5594 / 100000) (668750 / 1000000) (670350 / 1000000)
      (65003174409673356 / 159379567795840625)
      (32501587204836678 / 159379567795840625)
      (20252351 / 536280000) := by
  refine ⟨interval_9_7, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [minCornerSlack, minCapSlack, cornerSlack, capSlack, sweepCut, max_def]

private theorem interval_9_8 :
    Regime 9 (5594 / 100000) (670350 / 1000000) (670821 / 1000000)
      (1257008236337219800915205601 / 3126001644838644252181000000)
      (1257008236337219800915205601 / 6252003289677288504362000000)
      (49999185959 / 1341642000000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    Or.inr (by norm_num [max_def])⟩ <;> norm_num

/-- Interval 8 in dimension 9. -/
theorem certified_9_8 :
    CertifiedInterval 9 (5594 / 100000) (670350 / 1000000) (670821 / 1000000)
      (1257008236337219800915205601 / 3126001644838644252181000000)
      (1257008236337219800915205601 / 6252003289677288504362000000)
      (49999185959 / 1341642000000) := by
  refine ⟨interval_9_8, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [minCornerSlack, minCapSlack, cornerSlack, capSlack, sweepCut, max_def]

/-- The last interval straddles the squared Jung radius in dimension 9. -/
theorem jung_bracket_9 :
    ((670350 : ℝ) / 1000000) ^ 2 < (9 : ℝ) / (2 * (9 + 1)) ∧
    (9 : ℝ) / (2 * (9 + 1)) ≤ ((670821 : ℝ) / 1000000) ^ 2 := by
  norm_num

/-- The 8 intervals in dimension 9 cover the Jung range. -/
theorem sweep9 : Sweep 9 (5594 / 100000) := by
  intro r h0 hJ
  by_cases h1 : r ≤ 667200 / 1000000
  · exact ⟨_, _, _, _, _, h0, h1, certified_9_1.regime⟩
  by_cases h2 : r ≤ 667250 / 1000000
  · exact ⟨_, _, _, _, _, (le_of_not_ge h1), h2, certified_9_2.regime⟩
  by_cases h3 : r ≤ 667350 / 1000000
  · exact ⟨_, _, _, _, _, (le_of_not_ge h2), h3, certified_9_3.regime⟩
  by_cases h4 : r ≤ 667550 / 1000000
  · exact ⟨_, _, _, _, _, (le_of_not_ge h3), h4, certified_9_4.regime⟩
  by_cases h5 : r ≤ 667950 / 1000000
  · exact ⟨_, _, _, _, _, (le_of_not_ge h4), h5, certified_9_5.regime⟩
  by_cases h6 : r ≤ 668750 / 1000000
  · exact ⟨_, _, _, _, _, (le_of_not_ge h5), h6, certified_9_6.regime⟩
  by_cases h7 : r ≤ 670350 / 1000000
  · exact ⟨_, _, _, _, _, (le_of_not_ge h6), h7, certified_9_7.regime⟩
  have h8 : r ≤ 670821 / 1000000 := by
    apply (sq_le_sq₀ h0 (by norm_num : (0 : ℝ) ≤ 670821 / 1000000)).mp
    exact hJ.trans (by norm_num)
  exact ⟨_, _, _, _, _, (le_of_not_ge h7), h8, certified_9_8.regime⟩

end BorsukCov

end

end Papers.borsuk_d6_d8
