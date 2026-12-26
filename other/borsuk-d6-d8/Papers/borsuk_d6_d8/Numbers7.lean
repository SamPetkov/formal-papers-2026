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
# Section 7 Rational Interval Certificates (Dimension 7)

Exact rational interval bounds for dimension 7.
-/

namespace Papers.borsuk_d6_d8

@[expose] public section

namespace BorsukCov

private theorem interval_7_1 :
    Regime 7 (7640 / 100000) 0 (655720 / 1000000)
      (394829009594051152471 / 930488378638929625000)
      (394829009594051152471 / 1860976757277859250000)
      (43769551 / 819650000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    Or.inl (by norm_num)⟩ <;> norm_num

/-- Interval 1 in dimension 7. -/
theorem certified_7_1 :
    CertifiedInterval 7 (7640 / 100000) 0 (655720 / 1000000)
      (394829009594051152471 / 930488378638929625000)
      (394829009594051152471 / 1860976757277859250000)
      (43769551 / 819650000) := by
  refine ⟨interval_7_1, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [minCornerSlack, minCapSlack, cornerSlack, capSlack, sweepCut, max_def]

private theorem interval_7_2 :
    Regime 7 (7640 / 100000) (655720 / 1000000) (655770 / 1000000)
      (787758486447750339237 / 1858227577091110906250)
      (787758486447750339237 / 3716455154182221812500)
      (699657071 / 13115400000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    Or.inr (by norm_num [max_def])⟩ <;> norm_num

/-- Interval 2 in dimension 7. -/
theorem certified_7_2 :
    CertifiedInterval 7 (7640 / 100000) (655720 / 1000000) (655770 / 1000000)
      (787758486447750339237 / 1858227577091110906250)
      (787758486447750339237 / 3716455154182221812500)
      (699657071 / 13115400000) := by
  refine ⟨interval_7_2, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [minCornerSlack, minCapSlack, cornerSlack, capSlack, sweepCut, max_def]

private theorem interval_7_3 :
    Regime 7 (7640 / 100000) (655770 / 1000000) (655870 / 1000000)
      (3135853460202867013133 / 7410946607659338125000)
      (3135853460202867013133 / 14821893215318676250000)
      (698345431 / 13117400000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    Or.inr (by norm_num [max_def])⟩ <;> norm_num

/-- Interval 3 in dimension 7. -/
theorem certified_7_3 :
    CertifiedInterval 7 (7640 / 100000) (655770 / 1000000) (655870 / 1000000)
      (3135853460202867013133 / 7410946607659338125000)
      (3135853460202867013133 / 14821893215318676250000)
      (698345431 / 13117400000) := by
  refine ⟨interval_7_3, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [minCornerSlack, minCapSlack, cornerSlack, capSlack, sweepCut, max_def]

private theorem interval_7_4 :
    Regime 7 (7640 / 100000) (655870 / 1000000) (656070 / 1000000)
      (20431287374185479039 / 48468014725458484375)
      (20431287374185479039 / 96936029450916968750)
      (695721551 / 13121400000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    Or.inr (by norm_num [max_def])⟩ <;> norm_num

/-- Interval 4 in dimension 7. -/
theorem certified_7_4 :
    CertifiedInterval 7 (7640 / 100000) (655870 / 1000000) (656070 / 1000000)
      (20431287374185479039 / 48468014725458484375)
      (20431287374185479039 / 96936029450916968750)
      (695721551 / 13121400000) := by
  refine ⟨interval_7_4, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [minCornerSlack, minCapSlack, cornerSlack, capSlack, sweepCut, max_def]

private theorem interval_7_5 :
    Regime 7 (7640 / 100000) (656070 / 1000000) (656470 / 1000000)
      (1522606791112379154109 / 3639999089325221312500)
      (1522606791112379154109 / 7279998178650442625000)
      (690471391 / 13129400000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    Or.inr (by norm_num [max_def])⟩ <;> norm_num

/-- Interval 5 in dimension 7. -/
theorem certified_7_5 :
    CertifiedInterval 7 (7640 / 100000) (656070 / 1000000) (656470 / 1000000)
      (1522606791112379154109 / 3639999089325221312500)
      (1522606791112379154109 / 7279998178650442625000)
      (690471391 / 13129400000) := by
  refine ⟨interval_7_5, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [minCornerSlack, minCapSlack, cornerSlack, capSlack, sweepCut, max_def]

private theorem interval_7_6 :
    Regime 7 (7640 / 100000) (656470 / 1000000) (657270 / 1000000)
      (1462774387013543189799 / 3553814593597274312500)
      (1462774387013543189799 / 7107629187194548625000)
      (679961471 / 13145400000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    Or.inr (by norm_num [max_def])⟩ <;> norm_num

/-- Interval 6 in dimension 7. -/
theorem certified_7_6 :
    CertifiedInterval 7 (7640 / 100000) (656470 / 1000000) (657270 / 1000000)
      (1462774387013543189799 / 3553814593597274312500)
      (1462774387013543189799 / 7107629187194548625000)
      (679961471 / 13145400000) := by
  refine ⟨interval_7_6, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [minCornerSlack, minCapSlack, cornerSlack, capSlack, sweepCut, max_def]

private theorem interval_7_7 :
    Regime 7 (7640 / 100000) (657270 / 1000000) (658870 / 1000000)
      (1345170619632959474779 / 3385285522436180312500)
      (1345170619632959474779 / 6770571044872360625000)
      (658903231 / 13177400000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    Or.inr (by norm_num [max_def])⟩ <;> norm_num

/-- Interval 7 in dimension 7. -/
theorem certified_7_7 :
    CertifiedInterval 7 (7640 / 100000) (657270 / 1000000) (658870 / 1000000)
      (1345170619632959474779 / 3385285522436180312500)
      (1345170619632959474779 / 6770571044872360625000)
      (658903231 / 13177400000) := by
  refine ⟨interval_7_7, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [minCornerSlack, minCapSlack, cornerSlack, capSlack, sweepCut, max_def]

private theorem interval_7_8 :
    Regime 7 (7640 / 100000) (658870 / 1000000) (661438 / 1000000)
      (7264200643878659288090953 / 19534919408462482596625000)
      (7264200643878659288090953 / 39069838816924965193250000)
      (15624943039 / 330719000000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    Or.inr (by norm_num [max_def])⟩ <;> norm_num

/-- Interval 8 in dimension 7. -/
theorem certified_7_8 :
    CertifiedInterval 7 (7640 / 100000) (658870 / 1000000) (661438 / 1000000)
      (7264200643878659288090953 / 19534919408462482596625000)
      (7264200643878659288090953 / 39069838816924965193250000)
      (15624943039 / 330719000000) := by
  refine ⟨interval_7_8, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [minCornerSlack, minCapSlack, cornerSlack, capSlack, sweepCut, max_def]

/-- The last interval straddles the squared Jung radius in dimension 7. -/
theorem jung_bracket_7 :
    ((658870 : ℝ) / 1000000) ^ 2 < (7 : ℝ) / (2 * (7 + 1)) ∧
    (7 : ℝ) / (2 * (7 + 1)) ≤ ((661438 : ℝ) / 1000000) ^ 2 := by
  norm_num

/-- The 8 intervals in dimension 7 cover the Jung range. -/
theorem sweep7 : Sweep 7 (7640 / 100000) := by
  intro r h0 hJ
  by_cases h1 : r ≤ 655720 / 1000000
  · exact ⟨_, _, _, _, _, h0, h1, certified_7_1.regime⟩
  by_cases h2 : r ≤ 655770 / 1000000
  · exact ⟨_, _, _, _, _, (le_of_not_ge h1), h2, certified_7_2.regime⟩
  by_cases h3 : r ≤ 655870 / 1000000
  · exact ⟨_, _, _, _, _, (le_of_not_ge h2), h3, certified_7_3.regime⟩
  by_cases h4 : r ≤ 656070 / 1000000
  · exact ⟨_, _, _, _, _, (le_of_not_ge h3), h4, certified_7_4.regime⟩
  by_cases h5 : r ≤ 656470 / 1000000
  · exact ⟨_, _, _, _, _, (le_of_not_ge h4), h5, certified_7_5.regime⟩
  by_cases h6 : r ≤ 657270 / 1000000
  · exact ⟨_, _, _, _, _, (le_of_not_ge h5), h6, certified_7_6.regime⟩
  by_cases h7 : r ≤ 658870 / 1000000
  · exact ⟨_, _, _, _, _, (le_of_not_ge h6), h7, certified_7_7.regime⟩
  have h8 : r ≤ 661438 / 1000000 := by
    apply (sq_le_sq₀ h0 (by norm_num : (0 : ℝ) ≤ 661438 / 1000000)).mp
    exact hJ.trans (by norm_num)
  exact ⟨_, _, _, _, _, (le_of_not_ge h7), h8, certified_7_8.regime⟩

end BorsukCov

end

end Papers.borsuk_d6_d8
