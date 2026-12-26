module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Rota's Basis Conjecture for Two-Sums of Rank at Most Four Matroids and
All Rank-Five Matroids Without Three-Connected Simplification",
Hexagon 2612.01721v1 (2026), https://hexagonmath.org/2612.01721v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/rota-2sum-rank5-lean/tree/7da42aa3642cb3119ff633caa0c3a49606685cbc
-/

public import Papers.rota_2sum_rank5.Rank3PinnedBands

/-!
# Unconditional Corollaries B2a and B2b (Rank <= 3 Two-Sums and Direct Sums)

Section 4 of `Rank2And3PinnedBands`: purely analytic, zero-SAT Rota basis theorems for two-sums
and direct sums of rank <= 3 matroids.
-/

namespace Papers.rota_2sum_rank5

@[expose] public section

open Set Matroid
open scoped BigOperators

namespace Rota2Sum

/-! ### Section 4: Unconditional Corollaries B2a & B2b (100% Purely Analytic, ZERO SAT!) -/

section CorollariesB2

/-- **Corollary B2a (Cyclic-Band Form — 100% Unconditional, Zero SAT):**
For EVERY pair of matroids `M₁, M₂` of ranks `1 ≤ r₁ ≤ 3` and `1 ≤ r₂ ≤ 3`, non-loop non-coloop
basepoints `p₁, p₂`, and EVERY `k ≥ r₁ + r₂ - 1`, `twoSum M₁ p₁ M₂ p₂` admits cyclic
`(r₁ + r₂ - 1)`-bands of length `k` (up to row permutation). -/
theorem corollary_B2a_twoSum_rank_le_three_cyclicBandUpToPerm
    {α₁ α₂ : Type*}
    (M₁ : Matroid α₁) (p₁ : α₁) (M₂ : Matroid α₂) (p₂ : α₂)
    [M₁.RankFinite] [M₂.RankFinite]
    (hp₁ : M₁.IsNonloop p₁) (hnc₁ : ¬ M₁.IsColoop p₁)
    (hp₂ : M₂.IsNonloop p₂) (hnc₂ : ¬ M₂.IsColoop p₂)
    {r₁ r₂ k : ℕ} (hr₁ : 1 ≤ r₁) (hr₁3 : r₁ ≤ 3) (hr₂ : 1 ≤ r₂) (hr₂3 : r₂ ≤ 3)
    (h1 : M₁.eRank = r₁) (h2 : M₂.eRank = r₂) (hk : r₁ + r₂ - 1 ≤ k) :
    HasCyclicBandUpToPerm (twoSum M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂) (r₁ + r₂ - 1) k :=
  twoSum_hasCyclicBandUpToPerm M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂ hr₁ hr₂ hk
    (fun m hm => rank_le_three_pinned_cyclic_band h1 hr₁ hr₁3 (by omega) hm p₁)
    (fun m hm => rank_le_three_pinned_cyclic_band h2 hr₂ hr₂3 (by omega) hm p₂)

/-- **Corollary B2a (Rota's Basis Conjecture — 100% Unconditional, Zero SAT,
Zero External Hypotheses!):**
Every 2-sum of rank ≤ 3 matroids — including connected rank-5 girth-3 non-paving non-SBO
non-representable `F₇ ⊕₂ F₇⁻` and parallel-to-`p` extensions `F₇^{+p} ⊕₂ F₇⁻` — satisfies
Rota's Basis Conjecture! -/
theorem corollary_B2a_twoSum_rank_le_three_rota
    {α₁ α₂ : Type*}
    (M₁ : Matroid α₁) (p₁ : α₁) (M₂ : Matroid α₂) (p₂ : α₂)
    [M₁.RankFinite] [M₂.RankFinite]
    (hp₁ : M₁.IsNonloop p₁) (hnc₁ : ¬ M₁.IsColoop p₁)
    (hp₂ : M₂.IsNonloop p₂) (hnc₂ : ¬ M₂.IsColoop p₂)
    {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₁3 : r₁ ≤ 3) (hr₂ : 1 ≤ r₂) (hr₂3 : r₂ ≤ 3)
    (h1 : M₁.eRank = r₁) (h2 : M₂.eRank = r₂) :
    SatisfiesRota (twoSum M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂) (r₁ + r₂ - 1) :=
  satisfiesRota_of_hasCyclicBandUpToPerm
    (corollary_B2a_twoSum_rank_le_three_cyclicBandUpToPerm M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂
      hr₁ hr₁3 hr₂ hr₂3 h1 h2 le_rfl)

/-- **Order-Preserving Cyclic Bands for All 2-Sums of Rank ≤ 2 Matroids
(Arbitrary-Subset Pinned Bands):** -/
theorem corollary_B2b_twoSum_rank_le_two_cyclicBand
    {α₁ α₂ : Type*}
    (M₁ : Matroid α₁) (p₁ : α₁) (M₂ : Matroid α₂) (p₂ : α₂)
    [M₁.RankFinite] [M₂.RankFinite]
    (hp₁ : M₁.IsNonloop p₁) (hnc₁ : ¬ M₁.IsColoop p₁)
    (hp₂ : M₂.IsNonloop p₂) (hnc₂ : ¬ M₂.IsColoop p₂)
    {r₁ r₂ k : ℕ} (hr₁ : 1 ≤ r₁) (hr₁2 : r₁ ≤ 2) (hr₂ : 1 ≤ r₂) (hr₂2 : r₂ ≤ 2)
    (h1 : M₁.eRank = r₁) (h2 : M₂.eRank = r₂) (hk : r₁ + r₂ - 1 ≤ k) :
    HasCyclicBand (twoSum M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂) (r₁ + r₂ - 1) k :=
  twoSum_hasCyclicBand_of_arbitrary_pinned M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂ hr₁ hr₂ hk
    (fun P => by
      interval_cases r₁
      · exact rank1_arbitrary_pinned_cyclic_band h1 (by omega) p₁ P
      · exact rank2_arbitrary_pinned_cyclic_band h1 (by omega) p₁ P)
    (fun P => by
      interval_cases r₂
      · exact rank1_arbitrary_pinned_cyclic_band h2 (by omega) p₂ P
      · exact rank2_arbitrary_pinned_cyclic_band h2 (by omega) p₂ P)

private lemma single_le_fin_sum {t : ℕ} (r : Fin t → ℕ) (s : Fin t) : r s ≤ ∑ u, r u := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
  exact Nat.le_add_right _ _

/-- **Corollary B2b (Arbitrary Finite Direct Sums of Rank ≤ 3 Matroids — Zero SAT):** -/
theorem corollary_B2b_sigma_rank_le_three_rota {t : ℕ} {γ : Fin t → Type*}
    (N : (s : Fin t) → Matroid (γ s)) (r : Fin t → ℕ)
    (hNr : ∀ s, (N s).eRank = r s) (hr1 : ∀ s, 1 ≤ r s) (hr3 : ∀ s, r s ≤ 3) :
    SatisfiesRota (Matroid.sigma N) (∑ s, r s) :=
  sigma_satisfiesRota_of_components N r hNr (fun s =>
    rank_le_three_cyclic_band (hNr s) (hr1 s) (hr3 s) (single_le_fin_sum r s))

/-- **Corollary B2b (Direct Sum of 1 Rank ≤ 3 Two-Sum + Arbitrarily Many Rank ≤ 3 Matroids —
Zero SAT):** -/
theorem corollary_B2b_directSum_one_twoSum_rank_le_three_rota
    {α₁ α₂ : Type*} {t : ℕ} {γ : Fin t → Type*}
    (M₁ : Matroid α₁) (p₁ : α₁) (M₂ : Matroid α₂) (p₂ : α₂)
    [M₁.RankFinite] [M₂.RankFinite]
    (hp₁ : M₁.IsNonloop p₁) (hnc₁ : ¬ M₁.IsColoop p₁)
    (hp₂ : M₂.IsNonloop p₂) (hnc₂ : ¬ M₂.IsColoop p₂)
    {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₁3 : r₁ ≤ 3) (hr₂ : 1 ≤ r₂) (hr₂3 : r₂ ≤ 3)
    (h1 : M₁.eRank = r₁) (h2 : M₂.eRank = r₂)
    (N : (s : Fin t) → Matroid (γ s)) (r : Fin t → ℕ)
    (hNr : ∀ s, (N s).eRank = r s) (hNr1 : ∀ s, 1 ≤ r s) (hNr3 : ∀ s, r s ≤ 3) :
    SatisfiesRota ((twoSum M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂).sum (Matroid.sigma N))
      ((r₁ + r₂ - 1) + ∑ s, r s) :=
  rota_directSum_one_twoSum M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂ hr₁ hr₂ h1 h2 N r hNr
    (fun m hm => rank_le_three_pinned_cyclic_band h1 hr₁ hr₁3 (by omega) hm p₁)
    (fun m hm => rank_le_three_pinned_cyclic_band h2 hr₂ hr₂3 (by omega) hm p₂)
    (fun s => rank_le_three_cyclic_band (hNr s) (hNr1 s) (hNr3 s)
      (le_trans (single_le_fin_sum r s) (Nat.le_add_left _ _)))

/-- **Corollary B2b (Venn-4 Direct Sum of 2 Rank ≤ 3 Two-Sums + Arbitrarily Many Rank ≤ 3 Matroids
— Zero SAT):** -/
theorem corollary_B2b_directSum_two_twoSums_rank_le_three_rota
    {α₁ α₂ β₁ β₂ : Type*} {t : ℕ} {γ : Fin t → Type*}
    (M₁ : Matroid α₁) (p₁ : α₁) (M₂ : Matroid α₂) (p₂ : α₂)
    [M₁.RankFinite] [M₂.RankFinite]
    (hp₁ : M₁.IsNonloop p₁) (hnc₁ : ¬ M₁.IsColoop p₁)
    (hp₂ : M₂.IsNonloop p₂) (hnc₂ : ¬ M₂.IsColoop p₂)
    (K₁ : Matroid β₁) (q₁ : β₁) (K₂ : Matroid β₂) (q₂ : β₂)
    [K₁.RankFinite] [K₂.RankFinite]
    (hq₁ : K₁.IsNonloop q₁) (hncq₁ : ¬ K₁.IsColoop q₁)
    (hq₂ : K₂.IsNonloop q₂) (hncq₂ : ¬ K₂.IsColoop q₂)
    {r₁ r₂ s₁ s₂ : ℕ}
    (hr₁ : 1 ≤ r₁) (hr₁3 : r₁ ≤ 3) (hr₂ : 1 ≤ r₂) (hr₂3 : r₂ ≤ 3)
    (hs₁ : 1 ≤ s₁) (hs₁3 : s₁ ≤ 3) (hs₂ : 1 ≤ s₂) (hs₂3 : s₂ ≤ 3)
    (h1 : M₁.eRank = r₁) (h2 : M₂.eRank = r₂) (hk1 : K₁.eRank = s₁) (hk2 : K₂.eRank = s₂)
    (N : (u : Fin t) → Matroid (γ u)) (r : Fin t → ℕ)
    (hNr : ∀ u, (N u).eRank = r u) (hNr1 : ∀ u, 1 ≤ r u) (hNr3 : ∀ u, r u ≤ 3) :
    SatisfiesRota
      (((twoSum M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂).sum
        (twoSum K₁ q₁ K₂ q₂ hq₁ hncq₁ hq₂ hncq₂)).sum (Matroid.sigma N))
      ((r₁ + r₂ - 1) + (s₁ + s₂ - 1) + ∑ u, r u) :=
  rota_directSum_two_twoSums M₁ p₁ M₂ p₂ hp₁ hnc₁ hp₂ hnc₂ K₁ q₁ K₂ q₂ hq₁ hncq₁ hq₂ hncq₂
    hr₁ hr₂ hs₁ hs₂ h1 h2 hk1 hk2 N r hNr
    (fun m hm => rank_le_three_pinned_cyclic_band h1 hr₁ hr₁3 (by omega) hm p₁)
    (fun m hm => rank_le_three_pinned_cyclic_band h2 hr₂ hr₂3 (by omega) hm p₂)
    (fun m hm => rank_le_three_pinned_cyclic_band hk1 hs₁ hs₁3 (by omega) hm q₁)
    (fun m hm => rank_le_three_pinned_cyclic_band hk2 hs₂ hs₂3 (by omega) hm q₂)
    (fun u => rank_le_three_cyclic_band (hNr u) (hNr1 u) (hNr3 u)
      (le_trans (single_le_fin_sum r u) (Nat.le_add_left _ _)))

end CorollariesB2

end Rota2Sum

end

end Papers.rota_2sum_rank5
