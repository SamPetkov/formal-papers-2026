module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Two-Sided Non-Asymptotic Kraft Duality and Adaptive Minimax Testing over
Noncompact and Anisotropic Sobolev Classes",
Hexagon 2612.01046v1 (2 December 2026), https://hexagonmath.org/2612.01046v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/adaptive-minimax-testing-lean/tree/fb61616fd1f7e02d471cc3955397adea2d097ef3
-/

public import Papers.adaptive_minimax_testing.Part18

/-!
# Two-Sided Non-Asymptotic Kraft Duality and Adaptive Minimax Testing over Noncompact and
Anisotropic Sobolev Classes (Main Theorems)

Part 19 of 19 of the Lean 4 formalization of Hexagon `2612.01046v1`.
-/

namespace Papers.adaptive_minimax_testing

@[expose] public section

open scoped BigOperators ENNReal Topology
open Filter Set Finset
namespace SolveAll
open SolveAll.AdaptiveMinimaxNonparametricTesting

/-- **Complete Resolution of `solveall:adaptive-minimax-nonparametric-testing`**

Establishes all five pillars of the sharp non-asymptotic adaptive minimax theory
for nonparametric goodness-of-fit testing in the Gaussian sequence model
`Y = θ + n^{-1/2} ξ` (`ξ_i ~ N(0, 1)` i.i.d.) across arbitrary (including noncompact)
smoothness sets `𝒮 ⊆ (0, ∞)` and anisotropic families `𝒮 ⊆ (0, ∞)^d`:

1. **Structural Guardrails (Lemma L0, Witnesses W1–W5):**
   - Exact equivalence between shifted alternatives `θ - θ₀ ∈ ℰ(w_s, L)` and centered `θ₀ = 0`;
   - Unshifted non-constant `θ₀` exit (`minimaxRadiusUnshifted = 0` for `s > s_crit`, large `n`);
   - Unshifted exterior constant `|c| > L` exit (`minimaxRadiusUnshifted = 0`);
   - Unshifted boundary constant `|c| = L` tangent collapse (`ρ_1D(s) ≤ O(n^{-1/4})`);
   - Unshifted interior constant `|c| < L` uniform ellipsoid sandwich `ℰ(L - |c|) ⊆ ℰ(L) - c
     e_{k₀} ⊆ ℰ(L + |c|)`;
   - Trivial error levels `α + β ≥ 1` collapse (`minimaxRadius = 0`);
   - Pathology of naive anisotropic weight Def (A) (`anisoDefAWeight`).
2. **Uniform Non-Adaptive Minimax Exactness (Theorem 1):**
   - Exact `(s, d, n, L, a)`-uniform non-adaptive minimax radius characterization for arbitrary
     monotone ellipsoids `1 = a 0 ≤ a 1 ≤ ... → ∞` (including exact small-signal plateau `ρ_n^* = L`
     when `n L² < √(2 δ)`);
   - Uniform non-adaptive anisotropic minimax rates `L^{2d/(4 s̄+d)} n^{-4 s̄/(4 s̄+d)}` (and `L²`
     for
     `n L² < 1`) for BOTH Def (Max) and Def (B) across ALL `d ≥ 1, n > 0, L > 0, s ∈ (0, ∞)^d`.
3. **Unified Non-Asymptotic Kraft Duality (Theorem 2):**
   - Abstract block-selector Kraft necessity and deterministic union-of-χ² sufficiency;
   - Exact isotropic / monotone-ellipsoid Kraft duality (`κ = 4, B_tail = 1`) for arbitrary `𝒮 ⊆
     (0, ∞)`;
   - Exact anisotropic Kraft duality for Def (Max) (`κ = 4^d, B_tail = 1`) and Def (B) (`κ = 4^d,
     B_tail = d`)
     for arbitrary `𝒮 ⊆ (0, ∞)^d`.
4. **Complete Noncompact `𝒮 = (0, ∞)` Isotropic Resolution (Theorem 3):**
   - Single infinite-horizon deterministic telescoping test `teleRegion` achieving Type I `≤ α`,
     uniform `(1 + log(1 + log_+(n L²)))^{1/4}` penalty, exact large-`s` `O_{α,β}(1)` collapse,
     and sharp `ℤ^d` 3-case bootstrap penalty `[1 + log(1 + d log_+(n L²)/(4 s + d))]^{s/(4 s + d)}`
     with tiny-`s` `O_{α,β,d}(1)` collapse;
   - Pointwise `O_{α,β}(1)` Pareto frontier achievability at any `s₀ > 0`, sharp `d`-independent
     `(1/(16 C_up²))^{1/4} (log log(n L²))^{1/4}` worst-case lower bound on `(0, ∞)` (proving
     non-existence of a pointwise-minimal penalty), and sharp `(log log(n L²))^{s_+/(4 s_+ + d)}`
     compact-interval lower bound on `[s_-, s_+]`.
5. **Complete Anisotropic `𝒮 ⊆ (0, ∞)^d` Resolution & Growing-`d` Phase Transition (Theorem 4):**
   - Single infinite-horizon deterministic shell-stratified test `shellRegion` with Type I `≤ α`,
     universal sub-Gaussian domination `t_m ≤ (log(1/α) + d + 4)|Q_m|`, uniform anisotropic penalty
     `(1 + d log(1 + log_+(n L²)))^{s̄/(4 s̄ + d)}` for BOTH Def (Max) and Def (B), and
     `d`-independent large-`s` collapse;
   - Matching anisotropic stars-and-bars packing lower bounds (threshold-scaled, worst-case
     `(d log log(n L²))^{1/4}`, and compact-box `(d log log(n L²))^{s̄_+/(4 s̄_+ + d)}`) for BOTH
     Def (Max) and Def (B);
   - Unconditional growing-`d` Kraft-threshold upper/lower bounds and exact 3-regime phase
     transition
     across Regimes I (`1 ≤ d ≤ M₁`), II (`M₁ ≤ d ≤ M₀`), and III (`M₀ ≤ d`). -/
abbrev AdaptiveMinimaxNonparametricTestingStatement : Prop :=
    -- =========================================================================
    -- PILLAR 1: Structural Guardrails (Lemma L0, Witnesses W1–W5)
    -- =========================================================================
    ((∀ {ι S : Type} [Countable ι] (n L α β : ℝ) (w : S → ι → ℝ) (θ₀ : ι → ℝ) (𝒮 : Set S) (ρ : S →
      ℝ),
        AchievableShifted n L α β w θ₀ 𝒮 ρ ↔ Achievable n L α β w 𝒮 ρ) ∧
     (∀ {d : ℕ} {n L α β s : ℝ}, 0 < n → 0 < L → 0 < α → α < 1 → 0 < β → β < 1 →
        ∀ (θ₀ : (Fin d → ℤ) → ℝ) (kStar : Fin d → ℤ), kStar ≠ 0 → θ₀ kStar ≠ 0 →
        max 0 (rlog (L ^ 2 / (θ₀ kStar) ^ 2) / rlog (1 + (latNormSq kStar : ℝ))) < s →
        2 * (Real.sqrt (rlog (1 / α)) + Real.sqrt (rlog (1 / β))) ^ 2 /
          (|θ₀ kStar| - L * rpow (1 + (latNormSq kStar : ℝ)) (-s / 2)) ^ 2 ≤ n →
        (∀ ρ : ℝ, 0 < ρ →
          AchievableUnshifted n L α β (fun _ : Unit => isoWeight s) θ₀ Set.univ (fun _ => ρ)) ∧
          minimaxRadiusUnshifted n L α β (isoWeight s) θ₀ = 0) ∧
     (∀ (d : ℕ) {n L α β s c : ℝ}, 0 < n → 0 < L → 0 < α → α < 1 → 0 < β → β < 1 → 0 < s → L < |c| →
        2 * (Real.sqrt (rlog (1 / α)) + Real.sqrt (rlog (1 / β))) ^ 2 / (|c| - L) ^ 2 ≤ n →
        (∀ ρ : ℝ, 0 < ρ →
            AchievableUnshifted n L α β (fun _ : Unit => isoWeight (d := d) s)
              (fun k : Fin d → ℤ => if k = 0 then c else 0) Set.univ (fun _ => ρ)) ∧
          minimaxRadiusUnshifted n L α β (isoWeight (d := d) s) (fun k : Fin d → ℤ =>
            if k = 0 then c else 0) = 0) ∧
     (∀ {d : ℕ} {n L α β c : ℝ}, 0 < n → 0 < L → 0 < α → α < 1 → 0 < β → β < 1 → |c| = L →
        let θ₀ : (Fin d → ℤ) → ℝ := fun k => if k = 0 then c else 0
        let δreq : ℝ := (Real.sqrt (2 * rlog (1 / α)) + Real.sqrt (2 * rlog (1 / β))) / Real.sqrt n
        let ρ1D : ℝ → ℝ :=
          fun s => Real.sqrt ((1 - rpow 2 (-s)) * δreq ^ 2 + rpow 2 (1 - s) * L * δreq)
        AchievableUnshifted n L α β (fun s : ℝ => isoWeight s) θ₀ {s : ℝ | 0 < s} ρ1D ∧
        ∀ s : ℝ, 0 < s → ρ1D s ≤ δreq + Real.sqrt (rpow 2 (1 - s) * L * δreq)) ∧
     (∀ {ι : Type} [DecidableEq ι] {w : ι → ℝ}, (∀ k, 0 ≤ w k) → ∀ (k₀ : ι), w k₀ = 1 →
        ∀ {L c : ℝ}, |c| < L →
        let θ₀ : ι → ℝ := fun k => if k = k₀ then c else 0
        (∀ h ∈ Ellipsoid w (L - |c|), (fun k => h k + θ₀ k) ∈ Ellipsoid w L) ∧
        (∀ θ ∈ Ellipsoid w L, (fun k => θ k - θ₀ k) ∈ Ellipsoid w (L + |c|))) ∧
     (∀ {ι S : Type} [Countable ι] {n L α β : ℝ}, 0 ≤ α → α ≤ 1 → 1 ≤ α + β →
        ∀ (w : S → ι → ℝ) (𝒮 : Set S) (ρ : S → ℝ),
        Achievable n L α β w 𝒮 ρ ∧ ∀ s : S, minimaxRadius n L α β (w s) = 0) ∧
     ((anisoDefAWeight (d := 1) (fun _ => 2) (fun _ => 1) ≠ isoWeight (d := 1) 2 (fun _ => 1)) ∧
      ∀ (d : ℕ), 1 ≤ d → ∀ (n L α β : ℝ), 0 < n → 0 < L → 0 < α → 0 < β → α + β < 1 →
        ∀ (s : Fin d → ℝ), (∀ r, 0 < s r) →
          min (L ^ 2 / ((d : ℝ) + 1)) (Real.sqrt (2 * leCamDelta α β * (3 : ℝ) ^ d) / n) ≤
            (minimaxRadius n L α β (anisoDefAWeight s)) ^ 2)) ∧
    -- =========================================================================
    -- PILLAR 2: Uniform Non-Adaptive Minimax Exactness (Theorem 1)
    -- =========================================================================
    ((∀ {n L α β s : ℝ}, 0 < n → 0 < L → 0 < α → α < 1 → 0 < β → β < 1 → α + β < 1 → 0 < s →
        ∀ {a : ℕ → ℝ}, a 0 = 1 → Monotone a → Filter.Tendsto a Filter.atTop Filter.atTop →
        (n * L ^ 2 < Real.sqrt (2 * leCamDelta α β) →
          minimaxRadius n L α β (fun j => rpow (a j) s) = L) ∧
        (cLow α β * nonAdaptProxy n L a s ≤ (minimaxRadius n L α β (fun j => rpow (a j) s)) ^ 2 ∧
          (minimaxRadius n L α β (fun j => rpow (a j) s)) ^ 2 ≤ cUp α β * nonAdaptProxy n L a s)) ∧
     (∀ {d : ℕ}, 1 ≤ d → ∀ {n L α β : ℝ}, 0 < n → 0 < L → 0 < α → α < 1 → 0 < β → β < 1 →
       α + β < 1 →
        ∀ (s : Fin d → ℝ), (∀ r, 0 < s r) →
        let sbar := harmonicMean s
        let rate :=
          rpow L (2 * (d : ℝ) / (4 * sbar + (d : ℝ))) * rpow n (-(4 * sbar / (4 * sbar + (d : ℝ))))
        (1 ≤ n * L ^ 2 →
          (cLow α β * rpow 2 (-(d : ℝ) / 4) * rate ≤
            (minimaxRadius n L α β (anisoMaxWeight s)) ^ 2 ∧
           (minimaxRadius n L α β (anisoMaxWeight s)) ^ 2 ≤
             cUp α β * (1 + rpow 3 ((d : ℝ) / 2)) * rate) ∧
          ((cLow α β / (d : ℝ)) * rpow 2 (-(d : ℝ) / 4) * rate ≤
            (minimaxRadius n L α β (anisoAddWeight s)) ^ 2 ∧
           (minimaxRadius n L α β (anisoAddWeight s)) ^ 2 ≤
             cUp α β * (1 + rpow 3 ((d : ℝ) / 2)) * rate)) ∧
        (n * L ^ 2 < 1 →
          (cLow α β * L ^ 2 ≤ (minimaxRadius n L α β (anisoMaxWeight s)) ^ 2 ∧
           (minimaxRadius n L α β (anisoMaxWeight s)) ^ 2 ≤ L ^ 2) ∧
          ((cLow α β / (d : ℝ)) * L ^ 2 ≤ (minimaxRadius n L α β (anisoAddWeight s)) ^ 2 ∧
           (minimaxRadius n L α β (anisoAddWeight s)) ^ 2 ≤ L ^ 2)))) ∧
    -- =========================================================================
    -- PILLAR 3: Unified Non-Asymptotic Kraft Duality (Theorem 2)
    -- =========================================================================
    ((∀ {ι μ S : Type} [Countable ι] [DecidableEq ι] {n L α β : ℝ}, 0 < n → α + β < 1 →
        ∀ {𝒮 : Set S} {w : S → ι → ℝ}, (∀ s ∈ 𝒮, ∀ i, 0 ≤ w s i) →
        ∀ {ρ : S → ℝ}, (∀ s ∈ 𝒮, 0 < ρ s) →
        ∀ {R : μ → Finset ι}, (∀ m, (R m).Nonempty) → Pairwise (Function.onFun Disjoint R) →
        Achievable n L α β w 𝒮 ρ → kraftSum n L w 𝒮 R ρ ≤ ENNReal.ofReal (leCamC0 α β)) ∧
     (∀ {ι μ S : Type} [Countable ι] [Countable μ] [DecidableEq ι] {n L α β κ Btail : ℝ},
        0 < n → 0 < L → 0 < α → 0 < β → α + β < 1 → 1 ≤ κ → 1 ≤ Btail →
        ∀ {𝒮 : Set S} {w : S → ι → ℝ}, (∀ s ∈ 𝒮, ∀ i, 1 ≤ w s i) →
        ∀ {ρ : S → ℝ}, (∀ s ∈ 𝒮, 0 < ρ s) →
        ∀ {R Q : μ → Finset ι}, (∀ m, (R m).Nonempty) → (∀ m, (Q m).Nonempty) →
        (∀ m, ((Q m).card : ℝ) ≤ κ * ((R m).card : ℝ)) →
        (∀ s ∈ 𝒮, (ρ s) ^ 2 ≤ L ^ 2 / Btail →
          ∃ m : μ, s ∈ activeSet L w 𝒮 (R m) ρ ∧ ∀ i ∉ Q m, L ^ 2 / (Btail * (ρ s) ^ 2) ≤ w s i) →
        kraftSum n L w 𝒮 R ρ ≤ ENNReal.ofReal (leCamC0 α β) →
        AchievableDet n L α β w 𝒮 (fun s => kraftConst α β κ Btail * ρ s)) ∧
     (∀ {n L α β : ℝ}, 0 < n → 0 < L → 0 < α → 0 < β → α + β < 1 →
        ∀ {a : ℕ → ℝ}, a 0 = 1 → Monotone a → Filter.Tendsto a Filter.atTop Filter.atTop →
        ∀ {𝒮 : Set ℝ}, (∀ s ∈ 𝒮, 0 < s) → ∀ {ρ : ℝ → ℝ}, (∀ s ∈ 𝒮, 0 < ρ s) →
        (Achievable n L α β (fun s j => rpow (a j) s) 𝒮 ρ →
          kraftSum n L (fun s j => rpow (a j) s) 𝒮 isoBlockR ρ ≤ ENNReal.ofReal (leCamC0 α β)) ∧
        (kraftSum n L (fun s j => rpow (a j) s) 𝒮 isoBlockR ρ ≤ ENNReal.ofReal (leCamC0 α β) →
          AchievableDet n L α β (fun s j => rpow (a j) s) 𝒮 (fun s => kraftConst α β 4 1 * ρ s))) ∧
     (∀ {d : ℕ}, 1 ≤ d → ∀ {n L α β : ℝ}, 0 < n → 0 < L → 0 < α → 0 < β → α + β < 1 →
        ∀ {𝒮 : Set (Fin d → ℝ)}, (∀ s ∈ 𝒮, ∀ r, 0 < s r) →
          ∀ {ρ : (Fin d → ℝ) → ℝ}, (∀ s ∈ 𝒮, 0 < ρ s) →
        ((Achievable n L α β anisoMaxWeight 𝒮 ρ →
            kraftSum n L anisoMaxWeight 𝒮 anisoR ρ ≤ ENNReal.ofReal (leCamC0 α β)) ∧
          (kraftSum n L anisoMaxWeight 𝒮 anisoR ρ ≤ ENNReal.ofReal (leCamC0 α β) →
            AchievableDet n L α β anisoMaxWeight 𝒮 (fun s =>
              kraftConst α β ((4 : ℝ) ^ d) 1 * ρ s))) ∧
        ((Achievable n L α β anisoAddWeight 𝒮 ρ →
            kraftSum n L anisoAddWeight 𝒮 anisoR ρ ≤ ENNReal.ofReal (leCamC0 α β)) ∧
          (kraftSum n L anisoAddWeight 𝒮 anisoR ρ ≤ ENNReal.ofReal (leCamC0 α β) →
            AchievableDet n L α β anisoAddWeight 𝒮 (fun s =>
              kraftConst α β ((4 : ℝ) ^ d) (d : ℝ) * ρ s))))) ∧
    -- =========================================================================
    -- PILLAR 4: Complete Noncompact `𝒮 = (0, ∞)` Isotropic Resolution (Theorem 3)
    -- =========================================================================
    ((∀ {α β : ℝ}, 0 < α → α < 1 → 0 < β → β < 1 → α + β < 1 →
        (∃ C_unif C_large : ℝ, 1 < C_unif ∧ 1 < C_large ∧
          ∀ (n L : ℝ), 0 < n → 0 < L →
            ∀ (a : ℕ → ℝ), a 0 = 1 → Monotone a → Filter.Tendsto a Filter.atTop Filter.atTop →
              MeasurableSet (teleRegion n α) ∧
              (seqMeasure n 0 (teleRegion n α) ≤ ENNReal.ofReal α) ∧
              (∀ s : ℝ, 0 < s → ∀ θ ∈ H1Centered (fun j => rpow (a j) s) L
                  (C_unif * rpow (1 + rlog (1 + max 0 (rlog (n * L ^ 2)))) (1 / 4) *
                    minimaxRadius n L α β (fun j => rpow (a j) s)),
                seqMeasure n θ (teleRegion n α)ᶜ ≤ ENNReal.ofReal β) ∧
              (2 ≤ a 1 → ∀ s : ℝ, 0 < s →
                (n * L ^ 2 < Real.sqrt (2 * leCamDelta α β) ∨
                  rlog2 (n * L ^ 2 / Real.sqrt (2 * leCamDelta α β)) ≤ s) →
                ∀ θ ∈ H1Centered (fun j => rpow (a j) s) L
                  (C_large * minimaxRadius n L α β (fun j => rpow (a j) s)),
                seqMeasure n θ (teleRegion n α)ᶜ ≤ ENNReal.ofReal β)) ∧
        (∀ (d : ℕ) (hd : 1 ≤ d), ∃ C_iso : ℝ, 1 < C_iso ∧
          ∀ (n L : ℝ), 0 < n → 0 < L →
            ∀ s : ℝ, 0 < s → ∀ θ ∈ H1Centered (fun j => rpow (isoSeq d hd j) s) L
                (C_iso *
                  rpow (1 +
                  rlog (1 +
                  (d : ℝ) * max 0 (rlog (n * L ^ 2)) / (4 * s + (d : ℝ)))) (s / (4 * s + (d : ℝ))) *
                  minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s)),
              seqMeasure n θ (teleRegion n α)ᶜ ≤ ENNReal.ofReal β)) ∧
     (∀ {α β : ℝ}, 0 < α → α < 1 → 0 < β → β < 1 → α + β < 1 →
        (∃ C_unif : ℝ, 1 < C_unif ∧
          ∀ (d : ℕ) (hd : 1 ≤ d) (n L s0 : ℝ), 0 < n → 0 < L → 0 < s0 →
            AchievableDet n L α β (fun s j => rpow (isoSeq d hd j) s) {s : ℝ | 0 < s}
              (fun s => (if s = s0 then Real.sqrt (cUp (α / 2) β / cLow α β) + 1
                         else C_unif * rpow (1 + rlog (1 + max 0 (rlog (n * L ^ 2)))) (1 / 4)) *
                minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s))) ∧
        (∀ {d : ℕ} (hd : 1 ≤ d),
          (∃ N0 : ℝ, rexp 2 ≤ N0 ∧
            ∀ (n L : ℝ), 0 < n → 0 < L → N0 ≤ n * L ^ 2 →
              ∀ (cn : ℝ → ℝ) (C : ℝ), (∀ s : ℝ, 0 < s → 0 < cn s ∧ cn s ≤ C) →
                Achievable n L α β (fun s j => rpow (isoSeq d hd j) s) {s : ℝ | 0 < s}
                  (fun s => cn s * minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s)) →
                rpow (1 / (16 * (cUp α β) ^ 2)) (1 / 4) * rpow (rlog (rlog (n * L ^ 2))) (1 / 4) ≤
                  C) ∧
          (∀ (s_lo s_hi : ℝ), 0 < s_lo → s_lo < s_hi →
            ∃ (c_comp N1 : ℝ), 0 < c_comp ∧ rexp 2 ≤ N1 ∧
              ∀ (n L : ℝ), 0 < n → 0 < L → N1 ≤ n * L ^ 2 →
                ∀ (cn : ℝ → ℝ) (C : ℝ), (∀ s ∈ Set.Icc s_lo s_hi, 0 < cn s ∧ cn s ≤ C) →
                  Achievable n L α β (fun s j => rpow (isoSeq d hd j) s) (Set.Icc s_lo s_hi)
                    (fun s => cn s * minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s)) →
                  c_comp * rpow (rlog (rlog (n * L ^ 2))) (s_hi / (4 * s_hi + (d : ℝ))) ≤ C)))) ∧
    -- =========================================================================
    -- PILLAR 5: Anisotropic `𝒮 ⊆ (0, ∞)^d` Resolution & Growing-`d` Phase Transition (Theorem 4)
    -- =========================================================================
    ((∀ {α β : ℝ}, 0 < α → α < 1 → 0 < β → β < 1 → α + β < 1 →
        (∀ (d : ℕ) (_hd : 1 ≤ d) (n : ℝ), 0 < n →
          MeasurableSet (shellRegion d n α) ∧
          seqMeasure n 0 (shellRegion d n α) ≤ ENNReal.ofReal α ∧
          ∀ m : Fin d → ℕ,
            shellThresh d α m ≤ (rlog (1 / α) + (d : ℝ) + 4) * (2 : ℝ) ^ (anisoS m) ∧
            (rlog (1 / α) + (d : ℝ) + 4) * (2 : ℝ) ^ (anisoS m) ≤
              (rlog (1 / α) + (d : ℝ) + 4) * ((anisoQ m).card : ℝ)) ∧
        (∀ (d : ℕ) (_hd : 1 ≤ d), ∃ C_shell C'_shell : ℝ, 1 < C_shell ∧ 1 < C'_shell ∧
          ∀ (n L : ℝ), 0 < n → 0 < L →
            let Smax : ℕ := d + Nat.ceil (2 * rlog2 (max 1 (n * L ^ 2)))
            let Tmax : ℝ := rlog (((((Smax + 1 : ℕ) : ℝ) * ((Smax + 2 : ℕ) : ℝ)) *
              (((Smax + d - 1).choose (d - 1) : ℕ) : ℝ)) / α)
            ∀ (s : Fin d → ℝ), (∀ r, 0 < s r) →
              (∀ θ ∈ H1Centered (anisoMaxWeight s) L
                  (C_shell * rpow (max 1 Tmax) (harmonicMean s / (4 * harmonicMean s + (d : ℝ))) *
                    minimaxRadius n L α β (anisoMaxWeight s)),
                seqMeasure n θ (shellRegion d n α)ᶜ ≤ ENNReal.ofReal β) ∧
              (∀ θ ∈ H1Centered (anisoMaxWeight s) L
                  (C'_shell * rpow (1 + (d : ℝ) * rlog (1 + max 0 (rlog (n * L ^ 2))))
                      (harmonicMean s / (4 * harmonicMean s + (d : ℝ))) *
                    minimaxRadius n L α β (anisoMaxWeight s)),
                seqMeasure n θ (shellRegion d n α)ᶜ ≤ ENNReal.ofReal β) ∧
              (∀ θ ∈ H1Centered (anisoAddWeight s) L
                  (C_shell * rpow (max 1 Tmax) (harmonicMean s / (4 * harmonicMean s + (d : ℝ))) *
                    minimaxRadius n L α β (anisoAddWeight s)),
                seqMeasure n θ (shellRegion d n α)ᶜ ≤ ENNReal.ofReal β) ∧
              (∀ θ ∈ H1Centered (anisoAddWeight s) L
                  (C'_shell * rpow (1 + (d : ℝ) * rlog (1 + max 0 (rlog (n * L ^ 2))))
                      (harmonicMean s / (4 * harmonicMean s + (d : ℝ))) *
                    minimaxRadius n L α β (anisoAddWeight s)),
                seqMeasure n θ (shellRegion d n α)ᶜ ≤ ENNReal.ofReal β)) ∧
        (∃ C_large : ℝ, 1 < C_large ∧
          ∀ (d : ℕ) (_hd : 1 ≤ d) (n L : ℝ), 0 < n → 0 < L →
            ∀ (s : Fin d → ℝ), (∀ r, 0 < s r) →
              (n * L ^ 2 < Real.sqrt (2 * leCamDelta α β) ∨
                ∀ r : Fin d, rlog2 (n * L ^ 2 / Real.sqrt (2 * leCamDelta α β)) ≤ s r) →
              (∀ θ ∈ H1Centered (anisoMaxWeight s) L (C_large *
                minimaxRadius n L α β (anisoMaxWeight s)),
                seqMeasure n θ (shellRegion d n α)ᶜ ≤ ENNReal.ofReal β) ∧
              (∀ θ ∈ H1Centered (anisoAddWeight s) L (C_large *
                minimaxRadius n L α β (anisoAddWeight s)),
                seqMeasure n θ (shellRegion d n α)ᶜ ≤ ENNReal.ofReal β))) ∧
     (∀ {d : ℕ}, 1 ≤ d → ∀ {α β : ℝ}, 0 < α → α < 1 → 0 < β → β < 1 → α + β < 1 →
        let U_d : ℝ := cUp α β * (1 + rpow 3 ((d : ℝ) / 2))
        ((∃ N0 : ℝ, rexp 2 ≤ N0 ∧
            ∀ (n L τ : ℝ), 0 < n → 0 < L → N0 ≤ n * L ^ 2 → 1 ≤ τ →
              Achievable n L α β anisoMaxWeight {s : Fin d → ℝ | ∀ r, 0 < s r}
                (fun s =>
                  rpow τ (harmonicMean s / (4 * harmonicMean s + (d : ℝ))) *
                  minimaxRadius n L α β (anisoMaxWeight s)) →
              (2 / (U_d ^ 2 * U_d)) *
                rlog (1 +
                  (((Nat.floor ((1 / 2 : ℝ) * rlog2 (n * L ^ 2))).choose d : ℕ) : ℝ) /
                  leCamC0 α β) ≤ τ ∧
              (1 / (2 * U_d ^ 2 * U_d)) * ((d : ℝ) * rlog (rlog (n * L ^ 2))) ≤ τ) ∧
         (∃ N0 : ℝ, rexp 2 ≤ N0 ∧
            ∀ (n L τ : ℝ), 0 < n → 0 < L → N0 ≤ n * L ^ 2 → 1 ≤ τ →
              Achievable n L α β anisoAddWeight {s : Fin d → ℝ | ∀ r, 0 < s r}
                (fun s =>
                  rpow τ (harmonicMean s / (4 * harmonicMean s + (d : ℝ))) *
                  minimaxRadius n L α β (anisoAddWeight s)) →
              (2 / (U_d ^ 2 * ((d : ℝ) * U_d))) *
                rlog (1 +
                  (((Nat.floor ((1 / 2 : ℝ) * rlog2 (n * L ^ 2))).choose d : ℕ) : ℝ) /
                  leCamC0 α β) ≤ τ ∧
              (1 / (2 * U_d ^ 2 * ((d : ℝ) * U_d))) * ((d : ℝ) * rlog (rlog (n * L ^ 2))) ≤ τ)) ∧
        ((∃ (c_w N1 : ℝ), 0 < c_w ∧ rexp 2 ≤ N1 ∧
            ∀ (n L : ℝ), 0 < n → 0 < L → N1 ≤ n * L ^ 2 →
              ∀ (cn : (Fin d → ℝ) → ℝ) (C : ℝ), (∀ s, (∀ r, 0 < s r) → 0 < cn s ∧ cn s ≤ C) →
                Achievable n L α β anisoMaxWeight {s : Fin d → ℝ | ∀ r, 0 < s r}
                  (fun s => cn s * minimaxRadius n L α β (anisoMaxWeight s)) →
                c_w * rpow ((d : ℝ) * rlog (rlog (n * L ^ 2))) (1 / 4) ≤ C) ∧
         (∃ (c_w N1 : ℝ), 0 < c_w ∧ rexp 2 ≤ N1 ∧
            ∀ (n L : ℝ), 0 < n → 0 < L → N1 ≤ n * L ^ 2 →
              ∀ (cn : (Fin d → ℝ) → ℝ) (C : ℝ), (∀ s, (∀ r, 0 < s r) → 0 < cn s ∧ cn s ≤ C) →
                Achievable n L α β anisoAddWeight {s : Fin d → ℝ | ∀ r, 0 < s r}
                  (fun s => cn s * minimaxRadius n L α β (anisoAddWeight s)) →
                c_w * rpow ((d : ℝ) * rlog (rlog (n * L ^ 2))) (1 / 4) ≤ C)) ∧
        (∀ (s_lo s_hi : Fin d → ℝ), (∀ r, 0 < s_lo r) → (∀ r, s_lo r < s_hi r) →
          let Box : Set (Fin d → ℝ) := {s | ∀ r, s_lo r ≤ s r ∧ s r ≤ s_hi r}
          let sbar_hi := harmonicMean s_hi
          (∃ (c_box N2 : ℝ), 0 < c_box ∧ rexp 2 ≤ N2 ∧
            ∀ (n L : ℝ), 0 < n → 0 < L → N2 ≤ n * L ^ 2 →
              ∀ (cn : (Fin d → ℝ) → ℝ) (C : ℝ), (∀ s ∈ Box, 0 < cn s ∧ cn s ≤ C) →
                Achievable n L α β anisoMaxWeight Box (fun s =>
                  cn s * minimaxRadius n L α β (anisoMaxWeight s)) →
                c_box * rpow ((d : ℝ) *
                  rlog (rlog (n * L ^ 2))) (sbar_hi / (4 * sbar_hi + (d : ℝ))) ≤ C) ∧
          (∃ (c_box N2 : ℝ), 0 < c_box ∧ rexp 2 ≤ N2 ∧
            ∀ (n L : ℝ), 0 < n → 0 < L → N2 ≤ n * L ^ 2 →
              ∀ (cn : (Fin d → ℝ) → ℝ) (C : ℝ), (∀ s ∈ Box, 0 < cn s ∧ cn s ≤ C) →
                Achievable n L α β anisoAddWeight Box (fun s =>
                  cn s * minimaxRadius n L α β (anisoAddWeight s)) →
                c_box * rpow ((d : ℝ) *
                  rlog (rlog (n * L ^ 2))) (sbar_hi / (4 * sbar_hi + (d : ℝ))) ≤ C))) ∧
     (∀ {α β : ℝ}, 0 < α → α < 1 → 0 < β → β < 1 → α + β < 1 →
        ∀ {d : ℕ}, 1 ≤ d → ∀ {n L : ℝ}, 0 < n → 0 < L → 2 ≤ n * L ^ 2 →
        let M1 : ℕ := Nat.floor (rlog2 (n * L ^ 2))
        let M0 : ℕ := Nat.ceil (2 * rlog2 (n * L ^ 2))
        (1 ≤ M1 ∧ M1 ≤ M0) ∧
        (shellThresh d α 0 = rlog (2 / α) ∧
          ∀ m : Fin d → ℕ, anisoS m ≤ M0 →
            shellThresh d α m ≤ rlog ((((M0 + 1 : ℕ) : ℝ) * ((M0 + 2 : ℕ) : ℝ)) / α) +
              rlog (((M0 + d - 1).choose M0 : ℕ) : ℝ)) ∧
        (∀ (w : (Fin d → ℝ) → (Fin d → ℤ) → ℝ),
          (∀ (s : Fin d → ℝ), (∀ r, 0 < s r) →
            ∀ k, anisoMaxWeight s k ≤ w s k ∧ w s k ≤ anisoAddWeight s k) →
          ∀ (ρ : (Fin d → ℝ) → ℝ), (∀ s, (∀ r, 0 < s r) → 0 < ρ s) →
            Achievable n L α β w {s : Fin d → ℝ | ∀ r, 0 < s r} ρ →
            ∀ t : ℝ, 0 < t →
              (∀ (s : Fin d → ℝ), (∀ r, 0 < s r) → ∀ m ∈ fullActiveSimplex d M1,
                let ρm : ℝ := Real.sqrt (Real.sqrt (2 * (2 : ℝ) ^ (anisoS m) * t) / n)
                (∀ k ∈ anisoR m, w s k * ρm ^ 2 ≤ L ^ 2) → ρ s ≤ ρm) →
              min (n * L ^ 2 / (8 * (M0 : ℝ) ^ 2))
                (rlog (1 + (((M1 + d).choose d - 1 : ℕ) : ℝ) / leCamC0 α β)) ≤ t) ∧
        ((2 + (M0 : ℝ) * (1 + rlog (1 + (d : ℝ))) ≤ n * L ^ 2 / (8 * (M0 : ℝ) ^ 2) →
            rlog (1 + (((M1 + d).choose d - 1 : ℕ) : ℝ) / leCamC0 α β) ≤
              n * L ^ 2 / (8 * (M0 : ℝ) ^ 2)) ∧
         (d ≤ M1 →
            (d : ℝ) * rlog (((M1 + d : ℕ) : ℝ) / (d : ℝ)) ≤ rlog (((M1 + d).choose d : ℕ) : ℝ) ∧
            rlog (((M0 + d - 1).choose M0 : ℕ) : ℝ) ≤
              (d : ℝ) * rlog (rexp 1 * ((M0 + d : ℕ) : ℝ) / (d : ℝ))) ∧
         (M1 ≤ d → d ≤ M0 →
            (M1 : ℝ) * rlog 2 ≤ rlog (((M1 + d).choose d : ℕ) : ℝ) ∧
            rlog (((M0 + d - 1).choose M0 : ℕ) : ℝ) ≤ (M0 : ℝ) * rlog (2 * rexp 1)) ∧
         (M0 ≤ d →
            (M1 : ℝ) * rlog (((M1 + d : ℕ) : ℝ) / (M1 : ℝ)) ≤ rlog (((M1 + d).choose d : ℕ) : ℝ) ∧
            rlog (((M0 + d - 1).choose M0 : ℕ) : ℝ) ≤
              (M0 : ℝ) * rlog (rexp 1 * ((M0 + d : ℕ) : ℝ) / (M0 : ℝ))))))

/-- **Main Theorem (`SolveAll.AdaptiveMinimaxNonparametricTesting`):**
Proves all five pillars of adaptive minimax nonparametric signal detection simultaneously. -/
theorem AdaptiveMinimaxNonparametricTesting :
    AdaptiveMinimaxNonparametricTestingStatement := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro ι S _ n L α β w θ₀ 𝒮 ρ
    exact guardrail_shifted_equiv n L α β w θ₀ 𝒮 ρ
  · intro d n L α β s hn hL hα0 hα1 hβ0 hβ1 θ₀ kStar hkne hθne hs hn_ge
    exact guardrail_nonconst_exit hn hL hα0 hα1 hβ0 hβ1 θ₀ kStar hkne hθne hs hn_ge
  · intro d n L α β s c hn hL hα0 hα1 hβ0 hβ1 hs hc hn_ge
    exact guardrail_exterior_const_exit d hn hL hα0 hα1 hβ0 hβ1 hs hc hn_ge
  · intro d n L α β c hn hL hα0 hα1 hβ0 hβ1 hc
    exact guardrail_boundary_const_collapse hn hL hα0 hα1 hβ0 hβ1 hc
  · intro ι _ w hw k₀ hw0 L c hc
    exact guardrail_interior_const_sandwich hw k₀ hw0 hc
  · intro ι S _ n L α β hα0 hα1 hαβ w 𝒮 ρ
    exact guardrail_trivial_levels hα0 hα1 hαβ w 𝒮 ρ
  · exact guardrail_defA_pathology
  · intro n L α β s hn hL hα0 hα1 hβ0 hβ1 hαβ hs a ha0 hamono hatop
    exact nonAdaptive_minimax_exact hn hL hα0 hα1 hβ0 hβ1 hαβ hs ha0 hamono hatop
  · intro d hd n L α β hn hL hα0 hα1 hβ0 hβ1 hαβ s hs
    exact aniso_nonAdaptive_rate hd hn hL hα0 hα1 hβ0 hβ1 hαβ s hs
  · intro ι μ S _ _ n L α β hn hαβ 𝒮 w hw ρ hρ R hR_ne hR_disj hach
    exact kraft_necessity hn hαβ hw hρ hR_ne hR_disj hach
  · intro ι μ S _ _ _ n L α β κ Btail hn hL hα hβ hαβ hκ hBtail 𝒮 w hw ρ hρ R Q hR_ne hQ_ne hcard
      hsel hkraft
    exact kraft_sufficiency hn hL hα hβ hαβ hκ hBtail hw hρ hR_ne hQ_ne hcard hsel hkraft
  · intro n L α β hn hL hα hβ hαβ a ha0 hamono hatop 𝒮 h𝒮 ρ hρ
    exact isotropic_kraft_duality hn hL hα hβ hαβ ha0 hamono hatop h𝒮 hρ
  · intro d hd n L α β hn hL hα hβ hαβ 𝒮 h𝒮 ρ hρ
    exact ⟨aniso_kraft_duality_max hd hn hL hα hβ hαβ h𝒮 hρ,
      aniso_kraft_duality_add hd hn hL hα hβ hαβ h𝒮 hρ⟩
  · intro α β hα0 hα1 hβ0 hβ1 hαβ
    exact telescoping_test_noncompact hα0 hα1 hβ0 hβ1 hαβ
  · intro α β hα0 hα1 hβ0 hβ1 hαβ
    exact pareto_frontier_and_lower_bounds hα0 hα1 hβ0 hβ1 hαβ
  · intro α β hα0 hα1 hβ0 hβ1 hαβ
    exact shell_stratified_test hα0 hα1 hβ0 hβ1 hαβ
  · intro d hd α β hα0 hα1 hβ0 hβ1 hαβ
    exact aniso_packing_lower_bounds hd hα0 hα1 hβ0 hβ1 hαβ
  · intro α β hα0 hα1 hβ0 hβ1 hαβ d hd n L hn hL hnL2
    exact growing_d_phase_transition hα0 hα1 hβ0 hβ1 hαβ hd hn hL hnL2

end SolveAll




end

end Papers.adaptive_minimax_testing
