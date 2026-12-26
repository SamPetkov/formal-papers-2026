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
# Section 7 Rational Interval Certificates (Dimension 8)

Exact rational interval bounds for dimension 8.
-/

namespace Papers.borsuk_d6_d8

@[expose] public section

namespace BorsukCov

private theorem interval_8_1 :
    Regime 8 (6465 / 100000) 0 (662155 / 1000000)
      (635797030700099448804767 / 1464443502478824797000000)
      (635797030700099448804767 / 2928887004957649594000000)
      (2462030239 / 52972400000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    Or.inl (by norm_num)⟩ <;> norm_num

/-- Interval 1 in dimension 8. -/
theorem certified_8_1 :
    CertifiedInterval 8 (6465 / 100000) 0 (662155 / 1000000)
      (635797030700099448804767 / 1464443502478824797000000)
      (635797030700099448804767 / 2928887004957649594000000)
      (2462030239 / 52972400000) := by
  refine ⟨interval_8_1, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [minCornerSlack, minCapSlack, cornerSlack, capSlack, sweepCut, max_def]

private theorem interval_8_2 :
    Regime 8 (6465 / 100000) (662155 / 1000000) (662205 / 1000000)
      (1613384089008768836129 / 3719910958591957000000)
      (1613384089008768836129 / 7439821917183914000000)
      (2459381519 / 52976400000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    Or.inr (by norm_num [max_def])⟩ <;> norm_num

/-- Interval 2 in dimension 8. -/
theorem certified_8_2 :
    CertifiedInterval 8 (6465 / 100000) (662155 / 1000000) (662205 / 1000000)
      (1613384089008768836129 / 3719910958591957000000)
      (1613384089008768836129 / 7439821917183914000000)
      (2459381519 / 52976400000) := by
  refine ⟨interval_8_2, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [minCornerSlack, minCapSlack, cornerSlack, capSlack, sweepCut, max_def]

private theorem interval_8_3 :
    Regime 8 (6465 / 100000) (662205 / 1000000) (662305 / 1000000)
      (90084306187833086771051 / 208127980738817387000000)
      (90084306187833086771051 / 416255961477634774000000)
      (2454083479 / 52984400000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    Or.inr (by norm_num [max_def])⟩ <;> norm_num

/-- Interval 3 in dimension 8. -/
theorem certified_8_3 :
    CertifiedInterval 8 (6465 / 100000) (662205 / 1000000) (662305 / 1000000)
      (90084306187833086771051 / 208127980738817387000000)
      (90084306187833086771051 / 416255961477634774000000)
      (2454083479 / 52984400000) := by
  refine ⟨interval_8_3, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [minCornerSlack, minCapSlack, cornerSlack, capSlack, sweepCut, max_def]

private theorem interval_8_4 :
    Regime 8 (6465 / 100000) (662305 / 1000000) (662505 / 1000000)
      (207889337935434095961959 / 482289666554041775000000)
      (207889337935434095961959 / 964579333108083550000000)
      (2443484999 / 53000400000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    Or.inr (by norm_num [max_def])⟩ <;> norm_num

/-- Interval 4 in dimension 8. -/
theorem certified_8_4 :
    CertifiedInterval 8 (6465 / 100000) (662305 / 1000000) (662505 / 1000000)
      (207889337935434095961959 / 482289666554041775000000)
      (207889337935434095961959 / 964579333108083550000000)
      (2443484999 / 53000400000) := by
  refine ⟨interval_8_4, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [minCornerSlack, minCapSlack, cornerSlack, capSlack, sweepCut, max_def]

private theorem interval_8_5 :
    Regime 8 (6465 / 100000) (662505 / 1000000) (662905 / 1000000)
      (609893848037038252811717 / 1426941081503585357000000)
      (609893848037038252811717 / 2853882163007170714000000)
      (2422278439 / 53032400000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    Or.inr (by norm_num [max_def])⟩ <;> norm_num

/-- Interval 5 in dimension 8. -/
theorem certified_8_5 :
    CertifiedInterval 8 (6465 / 100000) (662505 / 1000000) (662905 / 1000000)
      (609893848037038252811717 / 1426941081503585357000000)
      (609893848037038252811717 / 2853882163007170714000000)
      (2422278439 / 53032400000) := by
  refine ⟨interval_8_5, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [minCornerSlack, minCapSlack, cornerSlack, capSlack, sweepCut, max_def]

private theorem interval_8_6 :
    Regime 8 (6465 / 100000) (662905 / 1000000) (663705 / 1000000)
      (27744159394444691501457 / 66075696997706201000000)
      (27744159394444691501457 / 132151393995412402000000)
      (2379826919 / 53096400000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    Or.inr (by norm_num [max_def])⟩ <;> norm_num

/-- Interval 6 in dimension 8. -/
theorem certified_8_6 :
    CertifiedInterval 8 (6465 / 100000) (662905 / 1000000) (663705 / 1000000)
      (27744159394444691501457 / 66075696997706201000000)
      (27744159394444691501457 / 132151393995412402000000)
      (2379826919 / 53096400000) := by
  refine ⟨interval_8_6, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [minCornerSlack, minCapSlack, cornerSlack, capSlack, sweepCut, max_def]

private theorem interval_8_7 :
    Regime 8 (6465 / 100000) (663705 / 1000000) (665305 / 1000000)
      (529233365499421911013157 / 1310913447813247949000000)
      (529233365499421911013157 / 2621826895626495898000000)
      (2294770279 / 53224400000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    Or.inr (by norm_num [max_def])⟩ <;> norm_num

/-- Interval 7 in dimension 8. -/
theorem certified_8_7 :
    CertifiedInterval 8 (6465 / 100000) (663705 / 1000000) (665305 / 1000000)
      (529233365499421911013157 / 1310913447813247949000000)
      (529233365499421911013157 / 2621826895626495898000000)
      (2294770279 / 53224400000) := by
  refine ⟨interval_8_7, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [minCornerSlack, minCapSlack, cornerSlack, capSlack, sweepCut, max_def]

private theorem interval_8_8 :
    Regime 8 (6465 / 100000) (665305 / 1000000) (666667 / 1000000)
      (1515609225310413010370295307 / 3899328039851842422721000000)
      (1515609225310413010370295307 / 7798656079703684845442000000)
      (55555111111 / 1333334000000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    Or.inr (by norm_num [max_def])⟩ <;> norm_num

/-- Interval 8 in dimension 8. -/
theorem certified_8_8 :
    CertifiedInterval 8 (6465 / 100000) (665305 / 1000000) (666667 / 1000000)
      (1515609225310413010370295307 / 3899328039851842422721000000)
      (1515609225310413010370295307 / 7798656079703684845442000000)
      (55555111111 / 1333334000000) := by
  refine ⟨interval_8_8, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [minCornerSlack, minCapSlack, cornerSlack, capSlack, sweepCut, max_def]

/-- The last interval straddles the squared Jung radius in dimension 8. -/
theorem jung_bracket_8 :
    ((665305 : ℝ) / 1000000) ^ 2 < (8 : ℝ) / (2 * (8 + 1)) ∧
    (8 : ℝ) / (2 * (8 + 1)) ≤ ((666667 : ℝ) / 1000000) ^ 2 := by
  norm_num

/-- The 8 intervals in dimension 8 cover the Jung range. -/
theorem sweep8 : Sweep 8 (6465 / 100000) := by
  intro r h0 hJ
  by_cases h1 : r ≤ 662155 / 1000000
  · exact ⟨_, _, _, _, _, h0, h1, certified_8_1.regime⟩
  by_cases h2 : r ≤ 662205 / 1000000
  · exact ⟨_, _, _, _, _, (le_of_not_ge h1), h2, certified_8_2.regime⟩
  by_cases h3 : r ≤ 662305 / 1000000
  · exact ⟨_, _, _, _, _, (le_of_not_ge h2), h3, certified_8_3.regime⟩
  by_cases h4 : r ≤ 662505 / 1000000
  · exact ⟨_, _, _, _, _, (le_of_not_ge h3), h4, certified_8_4.regime⟩
  by_cases h5 : r ≤ 662905 / 1000000
  · exact ⟨_, _, _, _, _, (le_of_not_ge h4), h5, certified_8_5.regime⟩
  by_cases h6 : r ≤ 663705 / 1000000
  · exact ⟨_, _, _, _, _, (le_of_not_ge h5), h6, certified_8_6.regime⟩
  by_cases h7 : r ≤ 665305 / 1000000
  · exact ⟨_, _, _, _, _, (le_of_not_ge h6), h7, certified_8_7.regime⟩
  have h8 : r ≤ 666667 / 1000000 := by
    apply (sq_le_sq₀ h0 (by norm_num : (0 : ℝ) ≤ 666667 / 1000000)).mp
    exact hJ.trans (by norm_num)
  exact ⟨_, _, _, _, _, (le_of_not_ge h7), h8, certified_8_8.regime⟩

end BorsukCov

end

end Papers.borsuk_d6_d8
