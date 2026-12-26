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
# Section 7 Rational Interval Certificates (Dimension 6)

Exact rational interval bounds for dimension 6.
-/

namespace Papers.borsuk_d6_d8

@[expose] public section

namespace BorsukCov

private theorem interval_6_1 :
    Regime 6 (9339 / 100000) 0 (647135 / 1000000)
      (1061030378610938251496707 / 2581913873729668368200000)
      (1061030378610938251496707 / 5163827747459336736400000)
      (3248651671 / 51770800000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    Or.inl (by norm_num)⟩ <;> norm_num

/-- Interval 1 in dimension 6. -/
theorem certified_6_1 :
    CertifiedInterval 6 (9339 / 100000) 0 (647135 / 1000000)
      (1061030378610938251496707 / 2581913873729668368200000)
      (1061030378610938251496707 / 5163827747459336736400000)
      (3248651671 / 51770800000) := by
  refine ⟨interval_6_1, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [minCornerSlack, minCapSlack, cornerSlack, capSlack, sweepCut, max_def]

private theorem interval_6_2 :
    Regime 6 (9339 / 100000) (647135 / 1000000) (647185 / 1000000)
      (13750899769592193207841 / 33490026432822058600000)
      (13750899769592193207841 / 66980052865644117200000)
      (3246063031 / 51774800000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    Or.inr (by norm_num [max_def])⟩ <;> norm_num

/-- Interval 2 in dimension 6. -/
theorem certified_6_2 :
    CertifiedInterval 6 (9339 / 100000) (647135 / 1000000) (647185 / 1000000)
      (13750899769592193207841 / 33490026432822058600000)
      (13750899769592193207841 / 66980052865644117200000)
      (3246063031 / 51774800000) := by
  refine ⟨interval_6_2, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [minCornerSlack, minCapSlack, cornerSlack, capSlack, sweepCut, max_def]

private theorem interval_6_3 :
    Regime 6 (9339 / 100000) (647185 / 1000000) (647285 / 1000000)
      (1054400701030312554935857 / 2572375663851598080200000)
      (1054400701030312554935857 / 5144751327703196160400000)
      (3240885151 / 51782800000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    Or.inr (by norm_num [max_def])⟩ <;> norm_num

/-- Interval 3 in dimension 6. -/
theorem certified_6_3 :
    CertifiedInterval 6 (9339 / 100000) (647185 / 1000000) (647285 / 1000000)
      (1054400701030312554935857 / 2572375663851598080200000)
      (1054400701030312554935857 / 5144751327703196160400000)
      (3240885151 / 51782800000) := by
  refine ⟨interval_6_3, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [minCornerSlack, minCapSlack, cornerSlack, capSlack, sweepCut, max_def]

private theorem interval_6_4 :
    Regime 6 (9339 / 100000) (647285 / 1000000) (647485 / 1000000)
      (1045578005854913054792057 / 2559692159615039136200000)
      (1045578005854913054792057 / 5119384319230078272400000)
      (3230526991 / 51798800000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    Or.inr (by norm_num [max_def])⟩ <;> norm_num

/-- Interval 4 in dimension 6. -/
theorem certified_6_4 :
    CertifiedInterval 6 (9339 / 100000) (647285 / 1000000) (647485 / 1000000)
      (1045578005854913054792057 / 2559692159615039136200000)
      (1045578005854913054792057 / 5119384319230078272400000)
      (3230526991 / 51798800000) := by
  refine ⟨interval_6_4, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [minCornerSlack, minCapSlack, cornerSlack, capSlack, sweepCut, max_def]

private theorem interval_6_5 :
    Regime 6 (9339 / 100000) (647485 / 1000000) (647885 / 1000000)
      (146855807966306993290351 / 362063177890155332600000)
      (146855807966306993290351 / 724126355780310665200000)
      (3209801071 / 51830800000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    Or.inr (by norm_num [max_def])⟩ <;> norm_num

/-- Interval 5 in dimension 6. -/
theorem certified_6_5 :
    CertifiedInterval 6 (9339 / 100000) (647485 / 1000000) (647885 / 1000000)
      (146855807966306993290351 / 362063177890155332600000)
      (146855807966306993290351 / 724126355780310665200000)
      (3209801071 / 51830800000) := by
  refine ⟨interval_6_5, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [minCornerSlack, minCapSlack, cornerSlack, capSlack, sweepCut, max_def]

private theorem interval_6_6 :
    Regime 6 (9339 / 100000) (647885 / 1000000) (648685 / 1000000)
      (993049487794736172105257 / 2484411907303355232200000)
      (993049487794736172105257 / 4968823814606710464400000)
      (3168310831 / 51894800000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    Or.inr (by norm_num [max_def])⟩ <;> norm_num

/-- Interval 6 in dimension 6. -/
theorem certified_6_6 :
    CertifiedInterval 6 (9339 / 100000) (647885 / 1000000) (648685 / 1000000)
      (993049487794736172105257 / 2484411907303355232200000)
      (993049487794736172105257 / 4968823814606710464400000)
      (3168310831 / 51894800000) := by
  refine ⟨interval_6_6, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [minCornerSlack, minCapSlack, cornerSlack, capSlack, sweepCut, max_def]

private theorem interval_6_7 :
    Regime 6 (9339 / 100000) (648685 / 1000000) (650285 / 1000000)
      (924112283539972848458857 / 2386238120998554720200000)
      (924112283539972848458857 / 4772476241997109440400000)
      (3085176751 / 52022800000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    Or.inr (by norm_num [max_def])⟩ <;> norm_num

/-- Interval 7 in dimension 6. -/
theorem certified_6_7 :
    CertifiedInterval 6 (9339 / 100000) (648685 / 1000000) (650285 / 1000000)
      (924112283539972848458857 / 2386238120998554720200000)
      (924112283539972848458857 / 4772476241997109440400000)
      (3085176751 / 52022800000) := by
  refine ⟨interval_6_7, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [minCornerSlack, minCapSlack, cornerSlack, capSlack, sweepCut, max_def]

private theorem interval_6_8 :
    Regime 6 (9339 / 100000) (650285 / 1000000) (653485 / 1000000)
      (112872422976019531531151 / 313929954466021316600000)
      (112872422976019531531151 / 627859908932042633200000)
      (2918294191 / 52278800000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    Or.inr (by norm_num [max_def])⟩ <;> norm_num

/-- Interval 8 in dimension 6. -/
theorem certified_6_8 :
    CertifiedInterval 6 (9339 / 100000) (650285 / 1000000) (653485 / 1000000)
      (112872422976019531531151 / 313929954466021316600000)
      (112872422976019531531151 / 627859908932042633200000)
      (2918294191 / 52278800000) := by
  refine ⟨interval_6_8, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [minCornerSlack, minCapSlack, cornerSlack, capSlack, sweepCut, max_def]

private theorem interval_6_9 :
    Regime 6 (9339 / 100000) (653485 / 1000000) (654654 / 1000000)
      (313882937237713622863097 / 900941769071278755500000)
      (313882937237713622863097 / 1801883538142557511000000)
      (17857035071 / 327327000000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    Or.inr (by norm_num [max_def])⟩ <;> norm_num

/-- Interval 9 in dimension 6. -/
theorem certified_6_9 :
    CertifiedInterval 6 (9339 / 100000) (653485 / 1000000) (654654 / 1000000)
      (313882937237713622863097 / 900941769071278755500000)
      (313882937237713622863097 / 1801883538142557511000000)
      (17857035071 / 327327000000) := by
  refine ⟨interval_6_9, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [minCornerSlack, minCapSlack, cornerSlack, capSlack, sweepCut, max_def]

/-- The last interval straddles the squared Jung radius in dimension 6. -/
theorem jung_bracket_6 :
    ((653485 : ℝ) / 1000000) ^ 2 < (6 : ℝ) / (2 * (6 + 1)) ∧
    (6 : ℝ) / (2 * (6 + 1)) ≤ ((654654 : ℝ) / 1000000) ^ 2 := by
  norm_num

/-- The 9 intervals in dimension 6 cover the Jung range. -/
theorem sweep6 : Sweep 6 (9339 / 100000) := by
  intro r h0 hJ
  by_cases h1 : r ≤ 647135 / 1000000
  · exact ⟨_, _, _, _, _, h0, h1, certified_6_1.regime⟩
  by_cases h2 : r ≤ 647185 / 1000000
  · exact ⟨_, _, _, _, _, (le_of_not_ge h1), h2, certified_6_2.regime⟩
  by_cases h3 : r ≤ 647285 / 1000000
  · exact ⟨_, _, _, _, _, (le_of_not_ge h2), h3, certified_6_3.regime⟩
  by_cases h4 : r ≤ 647485 / 1000000
  · exact ⟨_, _, _, _, _, (le_of_not_ge h3), h4, certified_6_4.regime⟩
  by_cases h5 : r ≤ 647885 / 1000000
  · exact ⟨_, _, _, _, _, (le_of_not_ge h4), h5, certified_6_5.regime⟩
  by_cases h6 : r ≤ 648685 / 1000000
  · exact ⟨_, _, _, _, _, (le_of_not_ge h5), h6, certified_6_6.regime⟩
  by_cases h7 : r ≤ 650285 / 1000000
  · exact ⟨_, _, _, _, _, (le_of_not_ge h6), h7, certified_6_7.regime⟩
  by_cases h8 : r ≤ 653485 / 1000000
  · exact ⟨_, _, _, _, _, (le_of_not_ge h7), h8, certified_6_8.regime⟩
  have h9 : r ≤ 654654 / 1000000 := by
    apply (sq_le_sq₀ h0 (by norm_num : (0 : ℝ) ≤ 654654 / 1000000)).mp
    exact hJ.trans (by norm_num)
  exact ⟨_, _, _, _, _, (le_of_not_ge h8), h9, certified_6_9.regime⟩

end BorsukCov

end

end Papers.borsuk_d6_d8
