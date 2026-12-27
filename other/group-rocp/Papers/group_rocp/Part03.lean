module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Decision-Optimal Conformal Prediction Sets under Group-, Label-, and
Localized-Conditional Guarantees",
Hexagon 2612.01048v1 (30 November 2026), https://hexagonmath.org/2612.01048v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/group-rocp-lean/tree/79d1c9dd4ef29f8d925ca70cd71126a58a00d10d
-/

public import Papers.group_rocp.Part02

/-!
# Decision-Optimal Conformal Prediction Sets under Group-, Label-, and Localized-Conditional
Guarantees (Part 3)

Part 3 of 6 of the Lean 4 formalization of Hexagon `2612.01048v1`.
-/

namespace Papers.group_rocp

@[expose] public section

open scoped BigOperators

namespace SolveAll.GroupLabelConditionalROCP

lemma mixEta_det_cov {n M : ℕ} {wt : Fin M → Fin (n + 1) → ℝ} {ω : Fin (n + 1) → ℝ}
    {α : Fin M → ℝ} (hwt : ∀ m i, 0 ≤ wt m i) (hω : ∀ i, 0 ≤ ω i ∧ ω i ≤ 1)
    (hα : ∀ m, 0 ≤ α m ∧ α m ≤ 1) (m : Fin M) :
    (1 - α m) * (∑ i : Fin (n + 1), wt m i) ≤
      ∑ i : Fin (n + 1), wt m i * (if ω i ≤ mixEta wt ω α then 1 else 0) := by
  have hle_q : weightedQuantile (wt m) ω (α m) ≤ mixEta wt ω α := by
    unfold mixEta
    have hM : (Finset.univ : Finset (Fin M)).Nonempty := ⟨m, Finset.mem_univ m⟩
    rw [dite_eq_left hM]
    exact Finset.le_sup' (fun m' => weightedQuantile (wt m') ω (α m')) (Finset.mem_univ m)
  calc
    (1 - α m) * (∑ i : Fin (n + 1), wt m i)
      ≤ ∑ i : Fin (n + 1), wt m i * (if ω i ≤ weightedQuantile (wt m) ω (α m) then 1 else 0) :=
        weightedQuantile_det_cov (hwt m) hω (hα m).1
    _ ≤ ∑ i : Fin (n + 1), wt m i * (if ω i ≤ mixEta wt ω α then 1 else 0) := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hwt m i)
        split_ifs with h1 h2
        · exact le_rfl
        · exact False.elim (h2 (le_trans h1 hle_q))
        · exact zero_le_one
        · exact le_rfl

/-- Raw Weighted `Mix-ROCP` prediction set. -/
noncomputable def mixROCPSet {X Y A U V : Type*} [Fintype Y] {n M : ℕ}
    (ℓ : A → Y → ℝ) (w : Fin M → X → Y → ℝ) (α : Fin M → ℝ)
    (κ : X → U → Anchor A Y) (valV : V → ℝ)
    (D_cal : Fin n → (X × Y) × (U × V)) (x : X) (u : U) (v : V) : Finset Y :=
  Finset.univ.filter fun y : Y =>
    let D_y := snocTuple D_cal ((x, y), (u, v))
    let wt := fun m i => w m (D_y i).1.1 (D_y i).1.2
    let ω := fun i => mixScore ℓ κ valV (D_y i).1.1 (D_y i).2.1 (D_y i).2.2 (D_y i).1.2
    mixScore ℓ κ valV x u v y ≤ mixEta wt ω α

open Classical in
/-- Sublevel-closed Weighted `Mix-ROCP` prediction set `C_tilde_Mix`:
always outputs an exact nonempty loss sublevel set (either `C_ora(x, u)` or `Y`) even when
label-conditional constraints `H ≠ ∅` are present (resolving Witness W9b). -/
noncomputable def mixROCPSublevelSet {X Y A U V : Type*} [Fintype Y] {n M : ℕ}
    (ℓ : A → Y → ℝ) (w : Fin M → X → Y → ℝ) (α : Fin M → ℝ)
    (κ : X → U → Anchor A Y) (valV : V → ℝ)
    (D_cal : Fin n → (X × Y) × (U × V)) (x : X) (u : U) (v : V) : Finset Y :=
  if mixROCPSet ℓ w α κ valV D_cal x u v = sublevelSet ℓ (κ x u) then
    sublevelSet ℓ (κ x u)
  else Finset.univ

lemma sublevelSet_subset_mixROCPSet {X Y A U V : Type*} [Fintype Y] {n M : ℕ}
    (ℓ : A → Y → ℝ) (w : Fin M → X → Y → ℝ) (α : Fin M → ℝ)
    (κ : X → U → Anchor A Y) {valV : V → ℝ} (hV : ∀ v, 0 ≤ valV v ∧ valV v ≤ 1)
    (D_cal : Fin n → (X × Y) × (U × V)) (x : X) (u : U) (v : V) :
    sublevelSet ℓ (κ x u) ⊆ mixROCPSet ℓ w α κ valV D_cal x u v := by
  intro y hy
  simp only [mixROCPSet, Finset.mem_filter, Finset.mem_univ, true_and]
  have hsc0 : mixScore ℓ κ valV x u v y = 0 := by simp [mixScore, hy]
  rw [hsc0]
  exact (mixEta_bounds fun i => mixScore_bounds ℓ κ hV _ _ _ _).1

lemma mixROCPSet_subset_mixROCPSublevelSet {X Y A U V : Type*} [Fintype Y] {n M : ℕ}
    (ℓ : A → Y → ℝ) (w : Fin M → X → Y → ℝ) (α : Fin M → ℝ)
    (κ : X → U → Anchor A Y) (valV : V → ℝ)
    (D_cal : Fin n → (X × Y) × (U × V)) (x : X) (u : U) (v : V) :
    mixROCPSet ℓ w α κ valV D_cal x u v ⊆ mixROCPSublevelSet ℓ w α κ valV D_cal x u v := by
  unfold mixROCPSublevelSet
  split_ifs with h
  · rw [h]
  · exact Finset.subset_univ _

lemma mixROCPSet_nonempty {X Y A U V : Type*} [Fintype Y] {n M : ℕ}
    (ℓ : A → Y → ℝ) (w : Fin M → X → Y → ℝ) (α : Fin M → ℝ)
    (κ : X → U → Anchor A Y) {valV : V → ℝ} (hV : ∀ v, 0 ≤ valV v ∧ valV v ≤ 1)
    (D_cal : Fin n → (X × Y) × (U × V)) (x : X) (u : U) (v : V) :
    (mixROCPSet ℓ w α κ valV D_cal x u v).Nonempty :=
  (sublevelSet_nonempty ℓ (κ x u)).mono (sublevelSet_subset_mixROCPSet ℓ w α κ hV D_cal x u v)

lemma mixROCPSublevelSet_nonempty {X Y A U V : Type*} [Fintype Y] {n M : ℕ}
    (ℓ : A → Y → ℝ) (w : Fin M → X → Y → ℝ) (α : Fin M → ℝ)
    (κ : X → U → Anchor A Y) {valV : V → ℝ} (hV : ∀ v, 0 ≤ valV v ∧ valV v ≤ 1)
    (D_cal : Fin n → (X × Y) × (U × V)) (x : X) (u : U) (v : V) :
    (mixROCPSublevelSet ℓ w α κ valV D_cal x u v).Nonempty :=
  (mixROCPSet_nonempty ℓ w α κ hV D_cal x u v).mono
    (mixROCPSet_subset_mixROCPSublevelSet ℓ w α κ valV D_cal x u v)

/-- **Lemma 5(2a): `mixROCPSublevelSet` ALWAYS outputs an exact nonempty loss sublevel set.** -/
theorem mixROCPSublevelSet_is_sublevel {X Y A U V : Type*} [Fintype Y] [Nonempty Y]
    [Finite A] [Nonempty A] {n M : ℕ}
    (ℓ : A → Y → ℝ) (w : Fin M → X → Y → ℝ) (α : Fin M → ℝ)
    (κ : X → U → Anchor A Y) (valV : V → ℝ)
    (D_cal : Fin n → (X × Y) × (U × V)) (x : X) (u : U) (v : V) :
    ∃ k : Anchor A Y, mixROCPSublevelSet ℓ w α κ valV D_cal x u v = sublevelSet ℓ k := by
  let := Fintype.ofFinite A
  unfold mixROCPSublevelSet
  split_ifs
  · exact ⟨κ x u, rfl⟩
  · exact ⟨anchorUniv ℓ, (sublevelSet_anchorUniv ℓ).symm⟩

/-- **Lemma 5(2b): Under covariate-only weights (`H = ∅`), raw `Mix-ROCP` automatically outputs
either `C_ora` or `Y` (`C_Mix = C_tilde_Mix`).** -/
theorem mixROCPSet_eq_sublevelSet_of_x_only {X Y A U V : Type*} [Fintype Y] {n M : ℕ}
    (ℓ : A → Y → ℝ) {w : Fin M → X → Y → ℝ}
    (hw_x : ∀ m x y₁ y₂, w m x y₁ = w m x y₂)
    (α : Fin M → ℝ) (κ : X → U → Anchor A Y) {valV : V → ℝ}
    (hV : ∀ v, 0 ≤ valV v ∧ valV v ≤ 1)
    (D_cal : Fin n → (X × Y) × (U × V)) (x : X) (u : U) (v : V) :
    mixROCPSet ℓ w α κ valV D_cal x u v = mixROCPSublevelSet ℓ w α κ valV D_cal x u v := by
  unfold mixROCPSublevelSet
  split_ifs with h
  · exact h
  -- Some y₀ ∉ C_ora is accepted; since weights & scores are identical for all y ∉ C_ora, ALL y ∈
  -- Y are accepted
  · have hex : ∃ y₀ : Y, y₀ ∉ sublevelSet ℓ (κ x u) ∧ y₀ ∈ mixROCPSet ℓ w α κ valV D_cal x u v := by
      by_contra hall
      push Not at hall
      apply h
      apply Finset.Subset.antisymm _ (sublevelSet_subset_mixROCPSet ℓ w α κ hV D_cal x u v)
      intro y hy
      by_contra hnot
      exact hall y hnot hy
    obtain ⟨y₀, hy₀_not, hy₀_mem⟩ := hex
    ext y
    simp only [Finset.mem_univ, iff_true]
    by_cases hy : y ∈ sublevelSet ℓ (κ x u)
    · exact sublevelSet_subset_mixROCPSet ℓ w α κ hV D_cal x u v hy
    · simp only [mixROCPSet, Finset.mem_filter, Finset.mem_univ, true_and] at hy₀_mem ⊢
      have hsc_eq : mixScore ℓ κ valV x u v y = mixScore ℓ κ valV x u v y₀ := by
        simp [mixScore, hy, hy₀_not]
      have hwt_eq : (fun m (i : Fin (n + 1)) =>
            w m (snocTuple D_cal ((x, y), (u, v)) i).1.1 (snocTuple D_cal ((x, y), (u, v)) i).1.2) =
          (fun m (i : Fin (n + 1)) =>
            w m (snocTuple D_cal ((x, y₀), (u, v)) i).1.1 (snocTuple D_cal ((x, y₀),
              (u, v)) i).1.2) := by
        funext m i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [snocTuple_last]
          exact hw_x m x y y₀
        · simp only [snocTuple_castSucc]
      have hω_eq : (fun i : Fin (n + 1) =>
            mixScore ℓ κ valV (snocTuple D_cal ((x, y), (u, v)) i).1.1
              (snocTuple D_cal ((x, y), (u, v)) i).2.1 (snocTuple D_cal ((x, y), (u, v)) i).2.2
              (snocTuple D_cal ((x, y), (u, v)) i).1.2) =
          (fun i : Fin (n + 1) =>
            mixScore ℓ κ valV (snocTuple D_cal ((x, y₀), (u, v)) i).1.1
              (snocTuple D_cal ((x, y₀), (u, v)) i).2.1 (snocTuple D_cal ((x, y₀), (u, v)) i).2.2
              (snocTuple D_cal ((x, y₀), (u, v)) i).1.2) := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [snocTuple_last]; exact hsc_eq
        · simp only [snocTuple_castSucc]
      rw [hsc_eq, hwt_eq, hω_eq]
      exact hy₀_mem

open Classical in
/-- **Lemma 5(1): Exact Finite-Sample Distribution-Free Weighted Coverage of `Mix-ROCP`.**
Holds simultaneously for ALL `m ∈ Fin M` (arbitrary overlapping groups `G`, label subsets `H`,
joint cells `g × h`, and nonnegative localization kernels), EVERY `n ≥ 0`, EVERY exchangeable
law `μ`, arbitrary score ties, and arbitrary anchor policy `κ` — for BOTH `C_Mix` and
sublevel-closed `C_tilde_Mix`. -/
theorem mixROCP_exact_coverage {X Y A U V : Type*} [Fintype X] [Fintype Y] [Fintype U] [Fintype V]
    {n M : ℕ} (ℓ : A → Y → ℝ)
    {w : Fin M → X → Y → ℝ} (hw : ∀ m x y, 0 ≤ w m x y)
    {α : Fin M → ℝ} (hα : ∀ m, 0 ≤ α m ∧ α m ≤ 1)
    (κ : X → U → Anchor A Y) {valV : V → ℝ} (hV : ∀ v, 0 ≤ valV v ∧ valV v ≤ 1)
    {μ : (Fin (n + 1) → (X × Y) × (U × V)) → ℝ} (hμ : IsExchangeable μ) (m : Fin M) :
    let E_w := ∑ D : Fin (n + 1) → (X × Y) × (U × V),
      μ D * w m (D (Fin.last n)).1.1 (D (Fin.last n)).1.2
    let E_raw := ∑ D : Fin (n + 1) → (X × Y) × (U × V),
      μ D * (w m (D (Fin.last n)).1.1 (D (Fin.last n)).1.2 *
        (if (D (Fin.last n)).1.2 ∈ mixROCPSet ℓ w α κ valV (Fin.init D)
            (D (Fin.last n)).1.1 (D (Fin.last n)).2.1 (D (Fin.last n)).2.2 then 1 else 0))
    let E_sub := ∑ D : Fin (n + 1) → (X × Y) × (U × V),
      μ D * (w m (D (Fin.last n)).1.1 (D (Fin.last n)).1.2 *
        (if (D (Fin.last n)).1.2 ∈ mixROCPSublevelSet ℓ w α κ valV (Fin.init D)
            (D (Fin.last n)).1.1 (D (Fin.last n)).2.1 (D (Fin.last n)).2.2 then 1 else 0))
    (1 - α m) * E_w ≤ E_raw ∧ E_raw ≤ E_sub := by
  dsimp only
  constructor
  · let F : ((X × Y) × (U × V)) → (Fin (n + 1) → (X × Y) × (U × V)) → ℝ := fun z D =>
      let wt := fun m' i => w m' (D i).1.1 (D i).1.2
      let ω := fun i => mixScore ℓ κ valV (D i).1.1 (D i).2.1 (D i).2.2 (D i).1.2
      if mixScore ℓ κ valV z.1.1 z.2.1 z.2.2 z.1.2 ≤ mixEta wt ω α then 1 else 0
    have hcov := weighted_exchangeability_coverage hμ
      (fun z => w m z.1.1 z.1.2) (α m) F
      (fun σ D i => by
        dsimp only [F]
        have heq := mixEta_perm_inv
          (fun m' k => w m' (D k).1.1 (D k).1.2)
          (fun k => mixScore ℓ κ valV (D k).1.1 (D k).2.1 (D k).2.2 (D k).1.2) α σ
        simpa only [Function.comp_def] using congrArg (fun t =>
          if mixScore ℓ κ valV (D (σ i)).1.1 (D (σ i)).2.1 (D (σ i)).2.2 (D (σ i)).1.2 ≤
          t then (1 : ℝ) else 0) heq)
      (fun D => mixEta_det_cov
        (fun m' i => hw m' (D i).1.1 (D i).1.2)
        (fun i => mixScore_bounds ℓ κ hV (D i).1.1 (D i).2.1 (D i).2.2 (D i).1.2) hα m)
    have hrhs_eq :
        ∑ D : Fin (n + 1) → (X × Y) × (U × V),
          μ D * (w m (D (Fin.last n)).1.1 (D (Fin.last n)).1.2 * F (D (Fin.last n)) D) =
        ∑ D : Fin (n + 1) → (X × Y) × (U × V),
          μ D * (w m (D (Fin.last n)).1.1 (D (Fin.last n)).1.2 *
            (if (D (Fin.last n)).1.2 ∈ mixROCPSet ℓ w α κ valV (Fin.init D)
                (D (Fin.last n)).1.1 (D (Fin.last n)).2.1 (D (Fin.last n)).2.2 then 1 else 0)) := by
      refine Finset.sum_congr rfl fun D _ => ?_
      congr 2
      have hsnoc : snocTuple (Fin.init D) (((D (Fin.last n)).1.1, (D (Fin.last n)).1.2),
          ((D (Fin.last n)).2.1, (D (Fin.last n)).2.2)) = D := by
        have : (((D (Fin.last n)).1.1, (D (Fin.last n)).1.2),
            ((D (Fin.last n)).2.1, (D (Fin.last n)).2.2)) = D (Fin.last n) := rfl
        rw [this]
        exact snocTuple_init_self D
      simp only [mixROCPSet, Finset.mem_filter, Finset.mem_univ, true_and, F, hsnoc]
    linarith
  · refine Finset.sum_le_sum fun D _ => mul_le_mul_of_nonneg_left ?_ (hμ.1.1 D)
    refine mul_le_mul_of_nonneg_left ?_ (hw m (D (Fin.last n)).1.1 (D (Fin.last n)).1.2)
    split_ifs with h1 h2
    · exact le_rfl
    · exact False.elim (h2 (mixROCPSet_subset_mixROCPSublevelSet ℓ w α κ valV _ _ _ _ h1))
    · exact zero_le_one
    · exact le_rfl

/-! ### Uniform `y`-Cap `η_hi(D_cal)` and Exact Conditional Risk Decomposition (Lemma 5(3)) -/

/-- Calibration-only upper quantile `q_hat_m^+(D_cal)` (depends ONLY on `D_cal`). -/
noncomputable def calQuantileHi {n : ℕ} (wt ω : Fin n → ℝ) (α_m : ℝ) : ℝ :=
  if α_m = 1 then 0
  else
    let Wtot := ∑ i : Fin n, wt i
    let rhs := (1 - α_m) * (Wtot + 1)
    if h : (Finset.univ : Finset (Fin n)).Nonempty then
      min 1 (Finset.univ.inf' h fun j : Fin n =>
        if rhs ≤ ∑ i : Fin n, wt i * (if ω i ≤ ω j then 1 else 0) then ω j else 1)
    else 1

/-- Calibration-only uniform threshold cap `η_hi(D_cal) = max_{m ∈ [M]} q_hat_m^+(D_cal)`. -/
noncomputable def mixEtaHi {n M : ℕ} (wt : Fin M → Fin n → ℝ)
    (ω : Fin n → ℝ) (α : Fin M → ℝ) : ℝ :=
  if hM : (Finset.univ : Finset (Fin M)).Nonempty then
    Finset.univ.sup' hM fun m : Fin M => calQuantileHi (wt m) ω (α m)
  else 0

lemma calQuantileHi_bounds {n : ℕ} {wt ω : Fin n → ℝ} {α_m : ℝ}
    (hω : ∀ i, 0 ≤ ω i ∧ ω i ≤ 1) :
    0 ≤ calQuantileHi wt ω α_m ∧ calQuantileHi wt ω α_m ≤ 1 := by
  unfold calQuantileHi
  dsimp only
  split_ifs with hα hne
  · exact ⟨le_rfl, zero_le_one⟩
  · constructor
    · refine le_min zero_le_one (Finset.le_inf' hne _ fun j _ => ?_)
      split_ifs
      · exact (hω j).1
      · exact zero_le_one
    · exact min_le_left _ _
  · exact ⟨zero_le_one, le_rfl⟩

lemma mixEtaHi_bounds {n M : ℕ} {wt : Fin M → Fin n → ℝ} {ω : Fin n → ℝ}
    {α : Fin M → ℝ} (hω : ∀ i, 0 ≤ ω i ∧ ω i ≤ 1) :
    0 ≤ mixEtaHi wt ω α ∧ mixEtaHi wt ω α ≤ 1 := by
  unfold mixEtaHi
  by_cases hM : (Finset.univ : Finset (Fin M)).Nonempty
  · rw [dite_eq_left hM]
    have ⟨m₀, hm₀⟩ := hM
    constructor
    · exact le_trans (calQuantileHi_bounds (wt := wt m₀) (α_m := α m₀) hω).1
        (Finset.le_sup' (fun m => calQuantileHi (wt m) ω (α m)) hm₀)
    · exact Finset.sup'_le hM _ fun m _ => (calQuantileHi_bounds hω).2
  · rw [dite_eq_right hM]
    exact ⟨le_rfl, zero_le_one⟩

lemma weightedQuantile_le_calQuantileHi {n : ℕ}
    {wt_cal ω_cal : Fin n → ℝ} {wt_new ω_new α_m : ℝ}
    (hwt_new0 : 0 ≤ wt_new) (hwt_new1 : wt_new ≤ 1)
    (hω_cal : ∀ i, 0 ≤ ω_cal i ∧ ω_cal i ≤ 1) (hω_new : 0 ≤ ω_new ∧ ω_new ≤ 1)
    (hα1 : α_m ≤ 1) :
    weightedQuantile (snocTuple wt_cal wt_new) (snocTuple ω_cal ω_new) α_m ≤
      calQuantileHi wt_cal ω_cal α_m := by
  by_cases hαeq1 : α_m = 1
  · simp [weightedQuantile, calQuantileHi, hαeq1]
  · have hω_snoc : ∀ i : Fin (n + 1), 0 ≤ snocTuple ω_cal ω_new i ∧ snocTuple ω_cal ω_new i ≤ 1 :=
      fun i => Fin.lastCases (by simpa using hω_new) (fun j => by simpa using hω_cal j) i
    have hq_le1 : weightedQuantile (snocTuple wt_cal wt_new) (snocTuple ω_cal ω_new) α_m ≤ 1 :=
      (weightedQuantile_bounds hω_snoc).2
    unfold calQuantileHi
    rw [ite_eq_right hαeq1]
    dsimp only
    split_ifs with hne
    · refine le_min hq_le1 (Finset.le_inf' hne _ fun j _ => ?_)
      split_ifs with hcond
      · unfold weightedQuantile
        dsimp only
        split_ifs with hguard
        · exact (hω_cal j).1
        · have hW_le : ∑ i : Fin (n + 1),
            snocTuple wt_cal wt_new i ≤ (∑ i : Fin n, wt_cal i) + 1 := by
            rw [Fin.sum_univ_castSucc]
            simp only [snocTuple_castSucc, snocTuple_last]
            linarith
          have hcov_ge : (1 - α_m) * (∑ i : Fin (n + 1), snocTuple wt_cal wt_new i) ≤
              ∑ i : Fin (n + 1), snocTuple wt_cal wt_new i *
                (if snocTuple ω_cal ω_new i ≤ snocTuple ω_cal ω_new j.castSucc then 1 else 0) := by
            rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
            simp only [snocTuple_castSucc, snocTuple_last]
            have hnew_nn : 0 ≤ wt_new * (if ω_new ≤ ω_cal j then 1 else 0) :=
              mul_nonneg hwt_new0 (by split_ifs <;> linarith)
            nlinarith
          have hle := Finset.inf'_le
            (fun k : Fin (n + 1) =>
              if (1 - α_m) * (∑ i : Fin (n + 1), snocTuple wt_cal wt_new i) ≤
                  ∑ i : Fin (n + 1), snocTuple wt_cal wt_new i *
                    (if snocTuple ω_cal ω_new i ≤ snocTuple ω_cal ω_new k then 1 else 0)
              then snocTuple ω_cal ω_new k else 1)
            (Finset.mem_univ j.castSucc)
          rw [ite_eq_left hcov_ge, snocTuple_castSucc] at hle
          exact hle
      · exact hq_le1
    · exact hq_le1

/-- **Lemma 5(3a): Uniform `y`-Cap `η_hat(D_y) ≤ η_hi(D_cal)` for every candidate `y ∈ Y`.** -/
theorem mixEta_le_mixEtaHi {X Y A U V : Type*} [Fintype Y] {n M : ℕ}
    (ℓ : A → Y → ℝ) {w : Fin M → X → Y → ℝ}
    (hw : ∀ m x y, 0 ≤ w m x y ∧ w m x y ≤ 1)
    {α : Fin M → ℝ} (hα : ∀ m, 0 ≤ α m ∧ α m ≤ 1)
    (κ : X → U → Anchor A Y) {valV : V → ℝ} (hV : ∀ v, 0 ≤ valV v ∧ valV v ≤ 1)
    (D_cal : Fin n → (X × Y) × (U × V)) (x : X) (u : U) (v : V) (y : Y) :
    let D_y := snocTuple D_cal ((x, y), (u, v))
    mixEta (fun m i => w m (D_y i).1.1 (D_y i).1.2)
      (fun i => mixScore ℓ κ valV (D_y i).1.1 (D_y i).2.1 (D_y i).2.2 (D_y i).1.2) α ≤
    mixEtaHi (fun m i => w m (D_cal i).1.1 (D_cal i).1.2)
      (fun i => mixScore ℓ κ valV (D_cal i).1.1 (D_cal i).2.1 (D_cal i).2.2 (D_cal i).1.2) α := by
  dsimp only
  unfold mixEta mixEtaHi
  by_cases hM : (Finset.univ : Finset (Fin M)).Nonempty
  · rw [dite_eq_left hM, dite_eq_left hM]
    refine Finset.sup'_le hM _ fun m _ => ?_
    refine le_trans ?_ (Finset.le_sup' (fun m' => calQuantileHi
      (fun i => w m' (D_cal i).1.1 (D_cal i).1.2)
      (fun i => mixScore ℓ κ valV (D_cal i).1.1 (D_cal i).2.1 (D_cal i).2.2 (D_cal i).1.2) (α m'))
      (Finset.mem_univ m))
    have hwt_eq : (fun i : Fin (n + 1) =>
          w m (snocTuple D_cal ((x, y), (u, v)) i).1.1 (snocTuple D_cal ((x, y), (u, v)) i).1.2) =
        snocTuple (fun i : Fin n => w m (D_cal i).1.1 (D_cal i).1.2) (w m x y) := by
      funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
    have hω_eq : (fun i : Fin (n + 1) =>
          mixScore ℓ κ valV (snocTuple D_cal ((x, y), (u, v)) i).1.1
            (snocTuple D_cal ((x, y), (u, v)) i).2.1 (snocTuple D_cal ((x, y), (u, v)) i).2.2
            (snocTuple D_cal ((x, y), (u, v)) i).1.2) =
        snocTuple (fun i : Fin n =>
          mixScore ℓ κ valV (D_cal i).1.1 (D_cal i).2.1 (D_cal i).2.2 (D_cal i).1.2)
          (mixScore ℓ κ valV x u v y) := by
      funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
    dsimp only
    rw [hwt_eq, hω_eq]
    exact weightedQuantile_le_calQuantileHi
      (hw m x y).1 (hw m x y).2
      (fun i => mixScore_bounds ℓ κ hV _ _ _ _)
      (mixScore_bounds ℓ κ hV x u v y) (hα m).2
  · rw [dite_eq_right hM, dite_eq_right hM]

/-- **Lemma 5(3b): Fast-Path Identity.** Whenever `η_hi(D_cal) < valV v`,
BOTH `C_Mix` and `C_tilde_Mix` equal `C_ora(x, u)` identically (zero calibration overhead). -/
theorem mixROCP_eq_ora_of_gt_etaHi {X Y A U V : Type*} [Fintype Y] {n M : ℕ}
    (ℓ : A → Y → ℝ) {w : Fin M → X → Y → ℝ}
    (hw : ∀ m x y, 0 ≤ w m x y ∧ w m x y ≤ 1)
    {α : Fin M → ℝ} (hα : ∀ m, 0 ≤ α m ∧ α m ≤ 1)
    (κ : X → U → Anchor A Y) {valV : V → ℝ} (hV : ∀ v, 0 ≤ valV v ∧ valV v ≤ 1)
    (D_cal : Fin n → (X × Y) × (U × V)) (x : X) (u : U) (v : V)
    (hgt : mixEtaHi (fun m i => w m (D_cal i).1.1 (D_cal i).1.2)
      (fun i => mixScore ℓ κ valV (D_cal i).1.1 (D_cal i).2.1 (D_cal i).2.2 (D_cal i).1.2) α <
        valV v) :
    mixROCPSet ℓ w α κ valV D_cal x u v = sublevelSet ℓ (κ x u) ∧
    mixROCPSublevelSet ℓ w α κ valV D_cal x u v = sublevelSet ℓ (κ x u) := by
  have hraw : mixROCPSet ℓ w α κ valV D_cal x u v = sublevelSet ℓ (κ x u) := by
    apply Finset.Subset.antisymm _ (sublevelSet_subset_mixROCPSet ℓ w α κ hV D_cal x u v)
    intro y hy
    by_contra hnot
    simp only [mixROCPSet, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    have hsc : mixScore ℓ κ valV x u v y = valV v := by simp [mixScore, hnot]
    rw [hsc] at hy
    have hcap := mixEta_le_mixEtaHi ℓ hw hα κ hV D_cal x u v y
    linarith
  refine ⟨hraw, ?_⟩
  unfold mixROCPSublevelSet
  rw [ite_eq_left hraw]

/-- Uniform finite grid value `gridVal L v = (v + 1) / L ∈ (0, 1]` on `Fin L` (`L > 0`). -/
noncomputable def gridVal (L : ℕ) (v : Fin L) : ℝ := ((v.val : ℝ) + 1) / (L : ℝ)

lemma gridVal_bounds {L : ℕ} (hL : 0 < L) (v : Fin L) :
    0 ≤ gridVal L v ∧ gridVal L v ≤ 1 := by
  unfold gridVal
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  constructor
  · positivity
  · rw [div_le_one hLpos]
    have hv : v.val + 1 ≤ L := v.isLt
    exact_mod_cast hv

lemma gridVal_pos {L : ℕ} (hL : 0 < L) (v : Fin L) : 0 < gridVal L v := by
  unfold gridVal
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  positivity

/-- Exact grid CDF bounds: for every `L > 0` and `η ∈ [0, 1]`,
`η - 1 / L ≤ Pr(gridVal L V ≤ η) ≤ η`. -/
theorem gridVal_cdf_bounds {L : ℕ} (hL : 0 < L) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    let p := (1 / (L : ℝ)) * ∑ v : Fin L, if gridVal L v ≤ η then (1 : ℝ) else 0
    η - 1 / (L : ℝ) ≤ p ∧ p ≤ η := by
  dsimp only
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  set k : ℕ := Nat.floor ((L : ℝ) * η)
  have hk_le_L : k ≤ L := by
    refine Nat.floor_le_of_le ?_
    nlinarith
  have hsum_eq : ∑ v : Fin L, (if gridVal L v ≤ η then (1 : ℝ) else 0) = (k : ℝ) := by
    have hfilt : (Finset.univ.filter fun v : Fin L => gridVal L v ≤ η) =
        Finset.univ.filter fun v : Fin L => v.val < k := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [gridVal]
      rw [div_le_iff₀ hLpos]
      have hiff : (v.val : ℝ) + 1 ≤ η * (L : ℝ) ↔ v.val + 1 ≤ k := by
        rw [mul_comm η (L : ℝ)]
        have : ((v.val + 1 : ℕ) : ℝ) = (v.val : ℝ) + 1 := by push_cast; rfl
        rw [← this]
        exact (Nat.le_floor_iff (mul_nonneg (le_of_lt hLpos) hη0)).symm
      rw [hiff]
      omega
    have hcard : (Finset.univ.filter fun v : Fin L => v.val < k).card = k := by
      let f : Fin k → Fin L := fun i => ⟨i.val, lt_of_lt_of_le i.isLt hk_le_L⟩
      have hbi : (Finset.univ.filter fun v : Fin L => v.val < k) = Finset.univ.image f := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hv; exact ⟨⟨v.val, hv⟩, rfl⟩
        · rintro ⟨i, rfl⟩; exact i.isLt
      rw [hbi, Finset.card_image_of_injective Finset.univ
        (show Function.Injective f from fun i j hij => Fin.ext (by
          simpa [f] using congrArg Fin.val hij))]
      simp
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hfilt, hcard]
  rw [hsum_eq]
  constructor
  · have hlt : (L : ℝ) * η < (k : ℝ) + 1 := Nat.lt_floor_add_one ((L : ℝ) * η)
    have h1 : (L : ℝ) * (η - 1 / (L : ℝ)) ≤ (k : ℝ) := by
      have : (L : ℝ) * (η - 1 / (L : ℝ)) = (L : ℝ) * η - 1 := by field_simp
      linarith
    have h2 : (1 / (L : ℝ)) * ((L : ℝ) * (η - 1 / (L : ℝ))) ≤ (1 / (L : ℝ)) * (k : ℝ) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : (1 / (L : ℝ)) * ((L : ℝ) * (η - 1 / (L : ℝ))) = η - 1 / (L : ℝ) := by field_simp
    linarith
  · have hle : (k : ℝ) ≤ (L : ℝ) * η := Nat.floor_le (mul_nonneg (le_of_lt hLpos) hη0)
    have h1 : (1 / (L : ℝ)) * (k : ℝ) ≤ (1 / (L : ℝ)) * ((L : ℝ) * η) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    have h2 : (1 / (L : ℝ)) * ((L : ℝ) * η) = η := by field_simp
    linarith

/-- Anchor kernel induced by a deterministic map `κ : X → U → Anchor A Y` and distribution `pU` on
`U`. -/
def inducedKernel {X Y A U : Type*} [Fintype U] [DecidableEq A] [DecidableEq Y]
    (κ : X → U → Anchor A Y) (pU : U → ℝ) : X → Anchor A Y → ℝ :=
  fun x k => ∑ u ∈ Finset.univ.filter (fun u : U => κ x u = k), pU u

lemma sum_inducedKernel {X Y A U : Type*} [Fintype U] [Fintype Y] [Fintype A]
    [DecidableEq A] [DecidableEq Y]
    (κ : X → U → Anchor A Y) (pU : U → ℝ) (x : X) (f : Anchor A Y → ℝ) :
    ∑ k : Anchor A Y, inducedKernel κ pU x k * f k = ∑ u : U, pU u * f (κ x u) := by
  unfold inducedKernel
  simp_rw [Finset.sum_mul]
  rw [← Finset.sum_fiberwise_of_maps_to (g := κ x) (fun u _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun u hu => ?_
  rw [(Finset.mem_filter.mp hu).2]

lemma isAnchorKernel_inducedKernel {X Y A U : Type*} [Fintype U] [Fintype Y] [Fintype A]
    [DecidableEq A] [DecidableEq Y]
    (κ : X → U → Anchor A Y) {pU : U → ℝ} (hpU : IsProbDist pU) :
    IsAnchorKernel (inducedKernel κ pU) := fun x => by
  refine ⟨fun k => Finset.sum_nonneg fun u _ => hpU.1 u, ?_⟩
  have h := sum_inducedKernel κ pU x (fun _ => 1)
  simp only [mul_one] at h
  rw [h, hpU.2]

/-- **Lemma 5(3c): Exact Conditional Risk Decomposition for BOTH `C_Mix` and `C_tilde_Mix`.**
For any fixed calibration set `D_cal`,
`E_{X, U, V}[r(X, C)] ≤ R_set(π) + η_hi(D_cal) * (M_min - R_set(π)) ≤ R(π) + η_hi(D_cal) * M_min`.
-/
theorem mixROCP_cond_risk_bound {X Y A U : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    [Fintype A] [Nonempty A] [Fintype U] [DecidableEq Y] [DecidableEq A] {n M L : ℕ}
    (hL : 0 < L) (ℓ : A → Y → ℝ) (hℓ : ∀ a y, 0 ≤ ℓ a y) (mode : RiskMode X)
    {P_X : X → ℝ} (hPX : IsProbDist P_X)
    {P_cond : X → Y → ℝ} (hPcond : ∀ x, IsProbDist (P_cond x))
    {w : Fin M → X → Y → ℝ} (hw : ∀ m x y, 0 ≤ w m x y ∧ w m x y ≤ 1)
    {α : Fin M → ℝ} (hα : ∀ m, 0 ≤ α m ∧ α m ≤ 1)
    (κ : X → U → Anchor A Y) {pU : U → ℝ} (hpU : IsProbDist pU)
    (D_cal : Fin n → (X × Y) × (U × Fin L))
    (useSublevel : Bool) :
    let C : X → U → Fin L → Finset Y :=
      if useSublevel then mixROCPSublevelSet ℓ w α κ (gridVal L) D_cal
      else mixROCPSet ℓ w α κ (gridVal L) D_cal
    let η_hi := mixEtaHi (fun m i => w m (D_cal i).1.1 (D_cal i).1.2)
      (fun i => mixScore ℓ κ (gridVal L) (D_cal i).1.1 (D_cal i).2.1 (D_cal i).2.2 (D_cal i).1.2) α
    let π := inducedKernel κ pU
    (∑ x : X, P_X x * ∑ u : U, pU u * ((1 / (L : ℝ)) * ∑ v : Fin L,
        setRisk ℓ mode (P_cond x) x (C x u v))) ≤
      kernelSetRisk ℓ mode P_X P_cond π + η_hi * (Mmin ℓ - kernelSetRisk ℓ mode P_X P_cond π) ∧
    kernelSetRisk ℓ mode P_X P_cond π + η_hi * (Mmin ℓ - kernelSetRisk ℓ mode P_X P_cond π) ≤
      kernelRisk ℓ mode P_X P_cond π + η_hi * Mmin ℓ := by
  dsimp only
  set C : X → U → Fin L → Finset Y :=
    if useSublevel then mixROCPSublevelSet ℓ w α κ (gridVal L) D_cal
    else mixROCPSet ℓ w α κ (gridVal L) D_cal
  set η_hi := mixEtaHi (fun m i => w m (D_cal i).1.1 (D_cal i).1.2)
    (fun i => mixScore ℓ κ (gridVal L) (D_cal i).1.1 (D_cal i).2.1 (D_cal i).2.2 (D_cal i).1.2) α
  set π := inducedKernel κ pU
  have hV := gridVal_bounds hL
  have hη_b : 0 ≤ η_hi ∧ η_hi ≤ 1 :=
    mixEtaHi_bounds fun i => mixScore_bounds ℓ κ hV _ _ _ _
  have hπ : IsAnchorKernel π := isAnchorKernel_inducedKernel κ hpU
  have hRset_b := kernelSetRisk_bounds ℓ hℓ mode hPX hPcond hπ
  have hRset_le := kernelSetRisk_le_kernelRisk ℓ mode hPX P_cond hπ
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  constructor
  · -- Pointwise average over v : Fin L for fixed (x, u)
    have hpt : ∀ (x : X) (u : U),
        (1 / (L : ℝ)) * ∑ v : Fin L, setRisk ℓ mode (P_cond x) x (C x u v) ≤
          (1 - η_hi) * setRisk ℓ mode (P_cond x) x (sublevelSet ℓ (κ x u)) + η_hi * Mmin ℓ := by
      intro x u
      set r_ora := setRisk ℓ mode (P_cond x) x (sublevelSet ℓ (κ x u))
      have hr_ora_b : 0 ≤ r_ora ∧ r_ora ≤ Mmin ℓ := by
        have hαr := riskAlpha_bounds mode (hPcond x) x (sublevelSet ℓ (κ x u))
        exact robustRisk_bounds ℓ hℓ (sublevelSet ℓ (κ x u)) (sublevelSet_nonempty ℓ (κ x u)) hαr.1
          hαr.2
      have hv_le : ∀ v : Fin L,
          setRisk ℓ mode (P_cond x) x (C x u v) ≤
            r_ora + (Mmin ℓ - r_ora) * (if gridVal L v ≤ η_hi then (1 : ℝ) else 0) := by
        intro v
        by_cases hle : gridVal L v ≤ η_hi
        · rw [ite_eq_left hle, mul_one]
          have hC_ne : (C x u v).Nonempty := by
            dsimp only [C]
            cases useSublevel
            · exact mixROCPSet_nonempty ℓ w α κ hV D_cal x u v
            · exact mixROCPSublevelSet_nonempty ℓ w α κ hV D_cal x u v
          have hαr := riskAlpha_bounds mode (hPcond x) x (C x u v)
          have hcap := (robustRisk_bounds ℓ hℓ (C x u v) hC_ne hαr.1 hαr.2).2
          unfold setRisk
          linarith
        · push Not at hle
          rw [ite_eq_right (not_le.mpr hle), mul_zero, add_zero]
          have heq := mixROCP_eq_ora_of_gt_etaHi ℓ hw hα κ hV D_cal x u v hle
          have hC_eq : C x u v = sublevelSet ℓ (κ x u) := by
            dsimp only [C]
            cases useSublevel
            · exact heq.1
            · exact heq.2
          rw [hC_eq]
      have hcdf := (gridVal_cdf_bounds hL hη_b.1 hη_b.2).2
      calc
        (1 / (L : ℝ)) * ∑ v : Fin L, setRisk ℓ mode (P_cond x) x (C x u v)
          ≤ (1 / (L : ℝ)) * ∑ v : Fin L,
              (r_ora + (Mmin ℓ - r_ora) * (if gridVal L v ≤ η_hi then (1 : ℝ) else 0)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => hv_le v) (by positivity)
        _ = r_ora +
          (Mmin ℓ - r_ora) *
          ((1 / (L : ℝ)) * ∑ v : Fin L, if gridVal L v ≤ η_hi then (1 : ℝ) else 0) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, ← Finset.mul_sum]
            have hL0 : (L : ℝ) ≠ 0 := ne_of_gt hLpos
            field_simp
        _ ≤ r_ora + (Mmin ℓ - r_ora) * η_hi := by
            have : 0 ≤ Mmin ℓ - r_ora := by linarith [hr_ora_b.2]
            nlinarith
        _ = (1 - η_hi) * r_ora + η_hi * Mmin ℓ := by ring
    calc
      ∑ x : X, P_X x * ∑ u : U,
        pU u * ((1 / (L : ℝ)) * ∑ v : Fin L, setRisk ℓ mode (P_cond x) x (C x u v))
        ≤ ∑ x : X, P_X x * ∑ u : U, pU u *
            ((1 - η_hi) * setRisk ℓ mode (P_cond x) x (sublevelSet ℓ (κ x u)) + η_hi * Mmin ℓ) := by
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hPX.1 x)
          exact Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hpt x u) (hpU.1 u)
      _ = (1 - η_hi) * kernelSetRisk ℓ mode P_X P_cond π + η_hi * Mmin ℓ := by
          have hinner : ∀ x : X, ∑ u : U, pU u *
              ((1 - η_hi) * setRisk ℓ mode (P_cond x) x (sublevelSet ℓ (κ x u)) + η_hi * Mmin ℓ) =
              (1 - η_hi) *
                (∑ k : Anchor A Y, π x k * setRisk ℓ mode (P_cond x) x (sublevelSet ℓ k)) +
              η_hi * Mmin ℓ := fun x => by
            simp_rw [mul_add, Finset.sum_add_distrib]
            congr 1
            · rw [sum_inducedKernel κ pU x (fun k => setRisk ℓ mode (P_cond x) x (sublevelSet ℓ k)),
                Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ => by ring
            · rw [← Finset.sum_mul, hpU.2, one_mul]
          simp_rw [hinner, mul_add, Finset.sum_add_distrib]
          congr 1
          · unfold kernelSetRisk
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by ring
          · rw [← Finset.sum_mul, hPX.2, one_mul]
      _ = kernelSetRisk ℓ mode P_X P_cond π +
        η_hi * (Mmin ℓ - kernelSetRisk ℓ mode P_X P_cond π) := by ring
  · nlinarith [hη_b.1, hRset_b.1, hRset_le]

/-! ## Section 4: Martingale/Chebyshev Concentration, `Mix-ROCP` Tail & Expectation (Lemma 5(4)),
Pilot Box, OGD & TV Transfer (Lemma 6) -/

/-- Markov's inequality on a finite probability space (strict threshold). -/
lemma finite_markov_lt {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ : IsProbDist μ)
    {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) {t : ℝ} (ht : 0 < t) :
    ∑ ω : Ω, μ ω * (if t < f ω then (1 : ℝ) else 0) ≤ (∑ ω : Ω, μ ω * f ω) / t := by
  rw [le_div_iff₀ ht, Finset.sum_mul]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases h : t < f ω
  · rw [ite_eq_left h, mul_one, mul_comm]
    nlinarith [hμ.1 ω]
  · rw [ite_eq_right h, mul_zero, zero_mul]
    exact mul_nonneg (hμ.1 ω) (hf ω)

/-- Markov's inequality on a finite probability space (non-strict threshold). -/
lemma finite_markov_le {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ : IsProbDist μ)
    {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) {t : ℝ} (ht : 0 < t) :
    ∑ ω : Ω, μ ω * (if t ≤ f ω then (1 : ℝ) else 0) ≤ (∑ ω : Ω, μ ω * f ω) / t := by
  rw [le_div_iff₀ ht, Finset.sum_mul]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases h : t ≤ f ω
  · rw [ite_eq_left h, mul_one, mul_comm]
    nlinarith [hμ.1 ω]
  · rw [ite_eq_right h, mul_zero, zero_mul]
    exact mul_nonneg (hμ.1 ω) (hf ω)

/-- Bijection `(Fin n → Z) × Z ≃ (Fin (n + 1) → Z)` splitting off the last coordinate. -/
def snocEquiv (n : ℕ) (Z : Type*) : (Fin n → Z) × Z ≃ (Fin (n + 1) → Z) where
  toFun p := snocTuple p.1 p.2
  invFun D := (Fin.init D, D (Fin.last n))
  left_inv := fun ⟨D, z⟩ => by
    ext i
    · simp [Fin.init, snocTuple]
    · simp [snocTuple]
  right_inv D := snocTuple_init_self D

lemma prodDist_snoc {Z : Type*} {n : ℕ} (q : Z → ℝ) (D : Fin n → Z) (z : Z) :
    prodDist (n + 1) q (snocTuple D z) = prodDist n q D * q z := by
  unfold prodDist
  rw [Fin.prod_univ_castSucc]
  simp only [snocTuple_castSucc, snocTuple_last]

/-- Product-distribution expectation splits off the last coordinate cleanly. -/
lemma prodDist_sum_snoc {Z : Type*} [Fintype Z] {n : ℕ} (q : Z → ℝ)
    (F : (Fin (n + 1) → Z) → ℝ) :
    ∑ D : Fin (n + 1) → Z, prodDist (n + 1) q D * F D =
      ∑ D : Fin n → Z, prodDist n q D * ∑ z : Z, q z * F (snocTuple D z) := by
  rw [← Equiv.sum_comp (snocEquiv n Z), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  change prodDist (n + 1) q (snocTuple D z) * F (snocTuple D z) =
    prodDist n q D * (q z * F (snocTuple D z))
  rw [prodDist_snoc]
  ring

/-- Prefix extraction of the first `k` coordinates of a `T`-tuple (`k ≤ T`). -/
def takePrefix {Z : Type*} {T : ℕ} (D : Fin T → Z) (k : ℕ) (hk : k ≤ T) : Fin k → Z :=
  fun j => D ⟨j.val, lt_of_lt_of_le j.isLt hk⟩

lemma takePrefix_snoc_castSucc {Z : Type*} {T : ℕ} (D : Fin T → Z) (z : Z) (i : Fin T) :
    takePrefix (snocTuple D z) i.val (le_of_lt (lt_trans i.isLt (Nat.lt_succ_self T))) =
      takePrefix D i.val (le_of_lt i.isLt) := by
  funext j
  simp only [takePrefix]
  have h1 : (⟨j.val, lt_trans j.isLt (lt_trans i.isLt (Nat.lt_succ_self T))⟩ : Fin (T + 1)) =
      (⟨j.val, lt_trans j.isLt i.isLt⟩ : Fin T).castSucc := rfl
  rw [h1, snocTuple_castSucc]

lemma takePrefix_snoc_last {Z : Type*} {T : ℕ} (D : Fin T → Z) (z : Z) :
    takePrefix (snocTuple D z) T (Nat.le_succ T) = D := by
  funext j
  simp only [takePrefix]
  have h1 : (⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_succ T)⟩ : Fin (T + 1)) = j.castSucc := rfl
  rw [h1, snocTuple_castSucc]

/-- Cumulative sum of an adapted step sequence `step k (D_{<k}) (D_k)` on `Fin T → Z`. -/
def adaptedSum {Z : Type*} (step : ∀ k : ℕ, (Fin k → Z) → Z → ℝ) :
    ∀ T : ℕ, (Fin T → Z) → ℝ :=
  fun T D => ∑ t : Fin T, step t.val (takePrefix D t.val (le_of_lt t.isLt)) (D t)

lemma adaptedSum_snoc {Z : Type*} (step : ∀ k : ℕ, (Fin k → Z) → Z → ℝ)
    (T : ℕ) (D : Fin T → Z) (z : Z) :
    adaptedSum step (T + 1) (snocTuple D z) = adaptedSum step T D + step T D z := by
  unfold adaptedSum
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.val_castSucc, snocTuple_castSucc]
    rw [takePrefix_snoc_castSucc]
  · simp only [Fin.val_last, snocTuple_last, takePrefix_snoc_last]

/-- **Martingale Difference Orthogonality (Mean Zero & Variance Bound):**
For ANY adapted step sequence with conditional mean `0` and conditional second moment `≤ V`
under i.i.d. draws from `q`, the `T`-step sum has exact mean `0` and second moment `≤ T * V`. -/
theorem martingale_sum_mean_and_sq {Z : Type*} [Fintype Z] {q : Z → ℝ} (hq : IsProbDist q)
    (step : ∀ k : ℕ, (Fin k → Z) → Z → ℝ) (V : ℝ)
    (hmean : ∀ (k : ℕ) (hist : Fin k → Z), ∑ z : Z, q z * step k hist z = 0)
    (hvar : ∀ (k : ℕ) (hist : Fin k → Z), ∑ z : Z, q z * (step k hist z) ^ 2 ≤ V) :
    ∀ T : ℕ,
      (∑ D : Fin T → Z, prodDist T q D * adaptedSum step T D = 0) ∧
      (∑ D : Fin T → Z, prodDist T q D * (adaptedSum step T D) ^ 2 ≤ (T : ℝ) * V) := by
  intro T
  induction T with
  | zero =>
    constructor <;> simp [adaptedSum]
  | succ T ih =>
    constructor
    · rw [prodDist_sum_snoc]
      have hinner : ∀ D : Fin T → Z,
          ∑ z : Z, q z * adaptedSum step (T + 1) (snocTuple D z) = adaptedSum step T D :=
            fun D => by
        simp_rw [adaptedSum_snoc, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hq.2, one_mul,
          hmean T D, add_zero]
      simp_rw [hinner]
      exact ih.1
    · rw [prodDist_sum_snoc]
      have hinner : ∀ D : Fin T → Z,
          ∑ z : Z, q z * (adaptedSum step (T + 1) (snocTuple D z)) ^ 2 ≤
            (adaptedSum step T D) ^ 2 + V := fun D => by
        have hexp : ∀ z : Z,
            q z * (adaptedSum step (T + 1) (snocTuple D z)) ^ 2 =
              q z * (adaptedSum step T D) ^ 2 +
              2 * adaptedSum step T D * (q z * step T D z) +
              q z * (step T D z) ^ 2 := fun z => by
          rw [adaptedSum_snoc]; ring
        simp_rw [hexp, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
          hq.2, one_mul, hmean T D, mul_zero, add_zero]
        linarith [hvar T D]
      calc
        ∑ D : Fin T →
          Z, prodDist T q D * ∑ z : Z, q z * (adaptedSum step (T + 1) (snocTuple D z)) ^ 2
          ≤ ∑ D : Fin T → Z, prodDist T q D * ((adaptedSum step T D) ^ 2 + V) :=
            Finset.sum_le_sum fun D _ => mul_le_mul_of_nonneg_left (hinner D) (prodDist_nonneg hq D)
        _ = (∑ D : Fin T → Z, prodDist T q D * (adaptedSum step T D) ^ 2) + V := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
              (isProbDist_prodDist T hq).2, one_mul]
        _ ≤ (T : ℝ) * V + V := by linarith [ih.2]
        _ = ((T + 1 : ℕ) : ℝ) * V := by push_cast; ring

/-- I.I.D. sample-average second-moment bound `E[(bar f - μ)^2] ≤ V / n` as a direct corollary
of martingale orthogonality. -/
lemma iid_avg_sq_le {Z : Type*} [Fintype Z] {q : Z → ℝ} (hq : IsProbDist q)
    {n : ℕ} (hn : 0 < n) (f : Z → ℝ) {V : ℝ}
    (hvar : ∑ z : Z, q z * (f z - ∑ z' : Z, q z' * f z') ^ 2 ≤ V) :
    let μ_f := ∑ z : Z, q z * f z
    ∑ D : Fin n → Z, prodDist n q D * (((1 / (n : ℝ)) * ∑ i : Fin n, f (D i)) - μ_f) ^ 2 ≤
      V / (n : ℝ) := by
  dsimp only
  set μ_f := ∑ z : Z, q z * f z
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let step : ∀ k : ℕ, (Fin k → Z) → Z → ℝ := fun _ _ z => f z - μ_f
  have hmean : ∀ (k : ℕ) (hist : Fin k → Z), ∑ z : Z, q z * step k hist z = 0 := fun _ _ => by
    dsimp only [step]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq.2, one_mul]
    linarith
  have hmart := (martingale_sum_mean_and_sq hq step V hmean (fun _ _ => hvar) n).2
  have hident : ∀ D : Fin n → Z,
      (((1 / (n : ℝ)) * ∑ i : Fin n, f (D i)) - μ_f) ^ 2 =
        (1 / ((n : ℝ) ^ 2)) * (adaptedSum step n D) ^ 2 := fun D => by
    have hdiff : ((1 / (n : ℝ)) * ∑ i : Fin n, f (D i)) - μ_f =
        (1 / (n : ℝ)) * adaptedSum step n D := by
      unfold adaptedSum step
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      field_simp
    rw [hdiff, mul_pow]
    ring
  simp_rw [hident]
  have hfactor : ∑ D : Fin n →
    Z, prodDist n q D * ((1 / ((n : ℝ) ^ 2)) * (adaptedSum step n D) ^ 2) =
      (1 / ((n : ℝ) ^ 2)) * ∑ D : Fin n → Z, prodDist n q D * (adaptedSum step n D) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun D _ => by ring
  rw [hfactor]
  calc
    (1 / ((n : ℝ) ^ 2)) * ∑ D : Fin n → Z, prodDist n q D * (adaptedSum step n D) ^ 2
      ≤ (1 / ((n : ℝ) ^ 2)) * ((n : ℝ) * V) :=
        mul_le_mul_of_nonneg_left hmart (by positivity)
    _ = V / (n : ℝ) := by
        have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
        field_simp

/-- Variance ≤ second moment for any finite random variable:
`∑ q z * (f z - μ_f)^2 ≤ ∑ q z * (f z)^2`. -/
lemma var_le_second_moment {Z : Type*} [Fintype Z] {q : Z → ℝ} (hq : IsProbDist q) (f : Z → ℝ) :
    ∑ z : Z, q z * (f z - ∑ z' : Z, q z' * f z') ^ 2 ≤ ∑ z : Z, q z * (f z) ^ 2 := by
  set μ_f := ∑ z' : Z, q z' * f z'
  have hexp : ∀ z : Z,
    q z * (f z - μ_f) ^ 2 = q z * (f z) ^ 2 - 2 * μ_f * (q z * f z) + q z * μ_f ^ 2 :=
    fun z => by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    hq.2, one_mul]
  nlinarith [sq_nonneg μ_f]

/-- One-sided Chebyshev tail inequality for i.i.d. averages. -/
lemma iid_chebyshev_lower {Z : Type*} [Fintype Z] {q : Z → ℝ} (hq : IsProbDist q)
    {n : ℕ} (hn : 0 < n) (f : Z → ℝ) {V t : ℝ} (ht : 0 < t)
    (hvar : ∑ z : Z, q z * (f z - ∑ z' : Z, q z' * f z') ^ 2 ≤ V) :
    let μ_f := ∑ z : Z, q z * f z
    ∑ D : Fin n → Z, prodDist n q D *
      (if (1 / (n : ℝ)) * ∑ i : Fin n, f (D i) < μ_f - t then (1 : ℝ) else 0) ≤
      V / ((n : ℝ) * t ^ 2) := by
  dsimp only
  set μ_f := ∑ z : Z, q z * f z
  have hsq_le := iid_avg_sq_le hq hn f hvar
  have hmarkov := finite_markov_lt (isProbDist_prodDist n hq)
    (f := fun D => (((1 / (n : ℝ)) * ∑ i : Fin n, f (D i)) - μ_f) ^ 2)
    (fun _ => sq_nonneg _) (sq_pos_of_pos ht)
  have hind : ∀ D : Fin n → Z,
      (if (1 / (n : ℝ)) * ∑ i : Fin n, f (D i) < μ_f - t then (1 : ℝ) else 0) ≤
      (if t ^ 2 < (((1 / (n : ℝ)) * ∑ i : Fin n, f (D i)) - μ_f) ^ 2 then (1 : ℝ) else 0) := by
    intro D
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; apply h2; nlinarith
    · exact zero_le_one
    · exact le_rfl
  calc
    ∑ D : Fin n →
      Z, prodDist n q D * (if (1 / (n : ℝ)) * ∑ i : Fin n, f (D i) < μ_f - t then (1 : ℝ) else 0)
      ≤ ∑ D : Fin n →
        Z, prodDist n q D *
        (if t ^ 2 < (((1 / (n : ℝ)) * ∑ i : Fin n, f (D i)) - μ_f) ^ 2 then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun D _ => mul_le_mul_of_nonneg_left (hind D) (prodDist_nonneg hq D)
    _ ≤ (∑ D : Fin n → Z, prodDist n q D * (((1 / (n : ℝ)) * ∑ i : Fin n, f (D i)) - μ_f) ^ 2) /
      t ^ 2 := hmarkov
    _ ≤ (V / (n : ℝ)) / t ^ 2 := div_le_div_of_nonneg_right hsq_le (sq_nonneg t)
    _ = V / ((n : ℝ) * t ^ 2) := div_div _ _ _

/-- Two-sided Chebyshev tail inequality for i.i.d. averages. -/
lemma iid_chebyshev_abs {Z : Type*} [Fintype Z] {q : Z → ℝ} (hq : IsProbDist q)
    {n : ℕ} (hn : 0 < n) (f : Z → ℝ) {V t : ℝ} (ht : 0 < t)
    (hvar : ∑ z : Z, q z * (f z - ∑ z' : Z, q z' * f z') ^ 2 ≤ V) :
    let μ_f := ∑ z : Z, q z * f z
    ∑ D : Fin n → Z, prodDist n q D *
      (if t < |(1 / (n : ℝ)) * ∑ i : Fin n, f (D i) - μ_f| then (1 : ℝ) else 0) ≤
      V / ((n : ℝ) * t ^ 2) := by
  dsimp only
  set μ_f := ∑ z : Z, q z * f z
  have hsq_le := iid_avg_sq_le hq hn f hvar
  have hmarkov := finite_markov_lt (isProbDist_prodDist n hq)
    (f := fun D => (((1 / (n : ℝ)) * ∑ i : Fin n, f (D i)) - μ_f) ^ 2)
    (fun _ => sq_nonneg _) (sq_pos_of_pos ht)
  have hind : ∀ D : Fin n → Z,
      (if t < |(1 / (n : ℝ)) * ∑ i : Fin n, f (D i) - μ_f| then (1 : ℝ) else 0) ≤
      (if t ^ 2 < (((1 / (n : ℝ)) * ∑ i : Fin n, f (D i)) - μ_f) ^ 2 then (1 : ℝ) else 0) := by
    intro D
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; apply h2
      have hsq : t ^ 2 < |(1 / (n : ℝ)) * ∑ i : Fin n, f (D i) - μ_f| ^ 2 := by nlinarith
      rwa [sq_abs] at hsq
    · exact zero_le_one
    · exact le_rfl
  calc
    ∑ D : Fin n →
      Z, prodDist n q D * (if t < |(1 / (n : ℝ)) * ∑ i : Fin n, f (D i) - μ_f| then (1 : ℝ) else 0)
      ≤ ∑ D : Fin n →
        Z, prodDist n q D *
        (if t ^ 2 < (((1 / (n : ℝ)) * ∑ i : Fin n, f (D i)) - μ_f) ^ 2 then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun D _ => mul_le_mul_of_nonneg_left (hind D) (prodDist_nonneg hq D)
    _ ≤ (∑ D : Fin n → Z, prodDist n q D * (((1 / (n : ℝ)) * ∑ i : Fin n, f (D i)) - μ_f) ^ 2) /
      t ^ 2 := hmarkov
    _ ≤ (V / (n : ℝ)) / t ^ 2 := div_le_div_of_nonneg_right hsq_le (sq_nonneg t)
    _ = V / ((n : ℝ) * t ^ 2) := div_div _ _ _

/-- **Dyadic Chebyshev Tail-to-Expectation Lemma:**
Any random variable `Z ∈ [0, 1]` satisfying `Pr(Z > c₀ + t) ≤ C / t^2` for all `t > 0`
satisfies the unconditional parametric expectation bound `E[Z] ≤ c₀ + 2 * √(2 * C)` (zero `log`
factor!). -/
lemma dyadic_expect_le {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ : IsProbDist μ)
    {Z : Ω → ℝ} (hZ : ∀ ω, 0 ≤ Z ω ∧ Z ω ≤ 1)
    {c₀ C : ℝ} (hc₀ : 0 ≤ c₀) (hC : 0 < C)
    (htail : ∀ t : ℝ, 0 < t → ∑ ω : Ω, μ ω * (if c₀ + t < Z ω then (1 : ℝ) else 0) ≤ C / t ^ 2) :
    ∑ ω : Ω, μ ω * Z ω ≤ c₀ + 2 * Real.sqrt (2 * C) := by
  set τ : ℝ := Real.sqrt (2 * C)
  have hτ_pos : 0 < τ := Real.sqrt_pos.mpr (by positivity)
  by_cases hτ1 : 1 ≤ τ
  · calc
      ∑ ω : Ω, μ ω * Z ω ≤ ∑ ω : Ω, μ ω * 1 :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hZ ω).2 (hμ.1 ω)
      _ = 1 := by simp [hμ.2]
      _ ≤ c₀ + 2 * τ := by linarith
  · push Not at hτ1
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / τ)
    have hpow_ge : 1 ≤ ((2 : ℝ) ^ K) * τ := by
      have h2K : (K : ℝ) ≤ (2 : ℝ) ^ K := by
        clear hK
        induction K with
        | zero => norm_num
        | succ k ih =>
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
          push_cast [pow_succ]
          linarith
      have h1 : 1 / τ ≤ (2 : ℝ) ^ K := le_trans (le_of_lt hK) h2K
      have := (div_le_iff₀ hτ_pos).mp h1
      linarith
    -- Pointwise dyadic bound for every z ∈ [0, 1]
    have hpt : ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
        z ≤ c₀ + τ + ∑ k ∈ Finset.range K, ((2 : ℝ) ^ k * τ) *
          (if c₀ + (2 : ℝ) ^ k * τ < z then (1 : ℝ) else 0) := by
      intro z hz0 hz1
      by_cases hle : z ≤ c₀ + τ
      · have hsum_nn : 0 ≤ ∑ k ∈ Finset.range K, ((2 : ℝ) ^ k * τ) *
            (if c₀ + (2 : ℝ) ^ k * τ < z then (1 : ℝ) else 0) :=
          Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (by split_ifs <;> linarith)
        linarith
      · push Not at hle
        have hKpos : 0 < K := by
          by_contra hK0
          have hKe : K = 0 := Nat.eq_zero_of_not_pos hK0
          rw [hKe, pow_zero, one_mul] at hpow_ge
          linarith
        -- Let S = {k ∈ range K | c₀ + 2^k * τ < z}; 0 ∈ S so S is nonempty
        set S := (Finset.range K).filter (fun k => c₀ + (2 : ℝ) ^ k * τ < z)
        have h0S : 0 ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_range, pow_zero, one_mul]
          exact ⟨hKpos, hle⟩
        set j := S.max' ⟨0, h0S⟩
        have hj_mem : j ∈ S := Finset.max'_mem S ⟨0, h0S⟩
        have hj_lt_K : j < K := Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1
        have hj_gt : c₀ + (2 : ℝ) ^ j * τ < z := (Finset.mem_filter.mp hj_mem).2
        have hz_le_next : z ≤ c₀ + (2 : ℝ) ^ (j + 1) * τ := by
          by_cases hlast : j + 1 = K
          · rw [hlast]; linarith
          · have hltK : j + 1 < K := lt_of_le_of_ne (Nat.succ_le_of_lt hj_lt_K) hlast
            by_contra hgt
            push Not at hgt
            have hmem : j + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hltK, hgt⟩
            have hle_max := Finset.le_max' S (j + 1) hmem
            omega
        have hsub : Finset.range (j + 1) ⊆ Finset.range K :=
          Finset.range_mono (Nat.succ_le_of_lt hj_lt_K)
        have hsum_ge : ∑ k ∈ Finset.range (j + 1), ((2 : ℝ) ^ k * τ) ≤
            ∑ k ∈ Finset.range K, ((2 : ℝ) ^ k * τ) *
              (if c₀ + (2 : ℝ) ^ k * τ < z then (1 : ℝ) else 0) := by
          calc
            ∑ k ∈ Finset.range (j + 1), ((2 : ℝ) ^ k * τ)
              = ∑ k ∈ Finset.range (j + 1), ((2 : ℝ) ^ k * τ) *
                  (if c₀ + (2 : ℝ) ^ k * τ < z then (1 : ℝ) else 0) := by
                refine Finset.sum_congr rfl fun k hk => ?_
                have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
                have hpow_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hkj
                have hlt_k : c₀ + (2 : ℝ) ^ k * τ < z := by nlinarith
                rw [ite_eq_left hlt_k, mul_one]
            _ ≤ ∑ k ∈ Finset.range K, ((2 : ℝ) ^ k * τ) *
                  (if c₀ + (2 : ℝ) ^ k * τ < z then (1 : ℝ) else 0) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ =>
                  mul_nonneg (by positivity) (by split_ifs <;> linarith)
        have hgeom : ∑ k ∈ Finset.range (j + 1), (2 : ℝ) ^ k = (2 : ℝ) ^ (j + 1) - 1 := by
          induction j + 1 with
          | zero => simp
          | succ m ihm =>
            rw [Finset.sum_range_succ, ihm, pow_succ]
            ring
        have hgeom_mul : ∑ k ∈ Finset.range (j + 1),
          ((2 : ℝ) ^ k * τ) = ((2 : ℝ) ^ (j + 1) - 1) * τ := by
          rw [← Finset.sum_mul, hgeom]
        linarith
    have hgeom_half : ∑ k ∈ Finset.range K, (1 / (2 : ℝ)) ^ k ≤ 2 := by
      have heq : ∀ N : ℕ, ∑ k ∈ Finset.range N, (1 / (2 : ℝ)) ^ k = 2 - 2 * (1 / (2 : ℝ)) ^ N := by
        intro N
        induction N with
        | zero => norm_num
        | succ m ihm =>
          rw [Finset.sum_range_succ, ihm, pow_succ]
          ring
      rw [heq K]
      have : 0 ≤ (1 / (2 : ℝ)) ^ K := by positivity
      linarith
    calc
      ∑ ω : Ω, μ ω * Z ω
        ≤ ∑ ω : Ω, μ ω * (c₀ + τ + ∑ k ∈ Finset.range K, ((2 : ℝ) ^ k * τ) *
            (if c₀ + (2 : ℝ) ^ k * τ < Z ω then (1 : ℝ) else 0)) :=
          Finset.sum_le_sum fun ω _ =>
            mul_le_mul_of_nonneg_left (hpt (Z ω) (hZ ω).1 (hZ ω).2) (hμ.1 ω)
      _ = c₀ + τ + ∑ k ∈ Finset.range K, ((2 : ℝ) ^ k * τ) *
            (∑ ω : Ω, μ ω * (if c₀ + (2 : ℝ) ^ k * τ < Z ω then (1 : ℝ) else 0)) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hμ.2, one_mul]
          congr 1
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          refine Finset.sum_congr rfl fun ω _ => by ring
      _ ≤ c₀ + τ + ∑ k ∈ Finset.range K, ((2 : ℝ) ^ k * τ) * (C / ((2 : ℝ) ^ k * τ) ^ 2) := by
          gcongr with k _
          exact htail ((2 : ℝ) ^ k * τ) (by positivity)
      _ = c₀ + τ + (C / τ) * ∑ k ∈ Finset.range K, (1 / (2 : ℝ)) ^ k := by
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
          have hτ0 : τ ≠ 0 := ne_of_gt hτ_pos
          rw [one_div, inv_pow]
          field_simp
      _ ≤ c₀ + τ + (C / τ) * 2 := by
          have hCτ : 0 ≤ C / τ := by positivity
          nlinarith
      _ = c₀ + 2 * τ := by
          have hτsq : τ ^ 2 = 2 * C := Real.sq_sqrt (by positivity)
          have hτ0 : τ ≠ 0 := ne_of_gt hτ_pos
          have h2C : (C / τ) * 2 = τ := by
            rw [div_mul_eq_mul_div, div_eq_iff hτ0]
            linarith
          linarith

/-! ### Lemma 5(4): Rare-Group Tail & Expectation Concentration of `η_hi(D_cal)` -/

/-- Joint distribution of one calibration/test sample `((X, Y), (U, V))` with `V ~ Unif(Fin L)`. -/
noncomputable def calSampleDist {X Y U : Type*} {L : ℕ}
    (P_X : X → ℝ) (P_cond : X → Y → ℝ) (pU : U → ℝ) :
    (X × Y) × (U × Fin L) → ℝ :=
  fun z => P_X z.1.1 * P_cond z.1.1 z.1.2 * pU z.2.1 * (1 / (L : ℝ))

lemma isProbDist_calSampleDist {X Y U : Type*} [Fintype X] [Fintype Y] [Fintype U] {L : ℕ}
    (hL : 0 < L) {P_X : X → ℝ} (hPX : IsProbDist P_X)
    {P_cond : X → Y → ℝ} (hPcond : ∀ x, IsProbDist (P_cond x))
    {pU : U → ℝ} (hpU : IsProbDist pU) :
    IsProbDist (calSampleDist (L := L) P_X P_cond pU) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  refine ⟨fun z => by
    unfold calSampleDist
    exact mul_nonneg (mul_nonneg (mul_nonneg (hPX.1 z.1.1) ((hPcond z.1.1).1 z.1.2)) (hpU.1 z.2.1))
      (by positivity), ?_⟩
  unfold calSampleDist
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have h1 : ∀ x : X, ∑ y : Y, ∑ p : U × Fin L, P_X x * P_cond x y * pU p.1 * (1 / (L : ℝ)) =
      P_X x := fun x => by
    have h2 : ∀ y : Y, ∑ p : U × Fin L, P_X x * P_cond x y * pU p.1 * (1 / (L : ℝ)) =
        P_X x * P_cond x y := fun y => by
      rw [Fintype.sum_prod_type]
      have h3 : ∀ u : U, ∑ _ : Fin L, P_X x * P_cond x y * pU u * (1 / (L : ℝ)) =
          P_X x * P_cond x y * pU u := fun u => by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hL0 : (L : ℝ) ≠ 0 := ne_of_gt hLpos
        field_simp
      simp_rw [h3, ← Finset.mul_sum, hpU.2, mul_one]
    simp_rw [h2, ← Finset.mul_sum, (hPcond x).2, mul_one]
  simp_rw [h1]
  exact hPX.2

/-- Key discrete characterization: if `η < calQuantileHi wt ω α_m` (for `η < 1`, `α_m < 1`, `n >
0`),
then the empirical weighted coverage excess at `η` is strictly below `(1 - α_m) / n`. -/
lemma calQuantileHi_gt_implies {n : ℕ} (hn : 0 < n)
    {wt ω : Fin n → ℝ} (hwt : ∀ i, 0 ≤ wt i)
    {α_m η : ℝ} (hα1 : α_m < 1)
    (hgt : η < calQuantileHi wt ω α_m) :
    (1 / (n : ℝ)) * ∑ i : Fin n, wt i * ((if ω i ≤ η then (1 : ℝ) else 0) - (1 - α_m)) <
      (1 - α_m) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  by_contra hle
  push Not at hle
  have hsum_ge : (1 - α_m) * ((∑ i : Fin n, wt i) + 1) ≤
      ∑ i : Fin n, wt i * (if ω i ≤ η then (1 : ℝ) else 0) := by
    have hmul : (1 - α_m) ≤ ∑ i : Fin n, wt i * ((if ω i ≤ η then (1 : ℝ) else 0) - (1 - α_m)) := by
      have := mul_le_mul_of_nonneg_left hle (le_of_lt hn_pos)
      have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      have hl : (n : ℝ) * ((1 - α_m) / (n : ℝ)) = 1 - α_m := by field_simp
      have hr : (n : ℝ) *
        ((1 / (n : ℝ)) * ∑ i : Fin n, wt i * ((if ω i ≤ η then (1 : ℝ) else 0) - (1 - α_m))) =
          ∑ i : Fin n, wt i * ((if ω i ≤ η then (1 : ℝ) else 0) - (1 - α_m)) := by field_simp
      linarith
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at hmul
    linarith
  have hWnn : 0 ≤ ∑ i : Fin n, wt i := Finset.sum_nonneg fun i _ => hwt i
  have hrhs_pos : 0 < (1 - α_m) * ((∑ i : Fin n, wt i) + 1) := mul_pos (by linarith) (by linarith)
  -- Therefore J = {i | ω i ≤ η ∧ 0 < wt i} is nonempty
  set J : Finset (Fin n) := Finset.univ.filter (fun i => ω i ≤ η ∧ 0 < wt i)
  have hJ_ne : J.Nonempty := by
    by_contra hJe
    rw [Finset.not_nonempty_iff_eq_empty] at hJe
    have hsum0 : ∑ i : Fin n, wt i * (if ω i ≤ η then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hω : ω i ≤ η
      · rw [ite_eq_left hω, mul_one]
        by_contra hwt_ne
        have hwt_pos : 0 < wt i := lt_of_le_of_ne (hwt i) (Ne.symm hwt_ne)
        have hmem : i ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hω, hwt_pos⟩
        rw [hJe] at hmem
        exact Finset.notMem_empty i hmem
      · rw [ite_eq_right hω, mul_zero]
    linarith
  obtain ⟨jStar, hjStar_mem, hjStar_eq⟩ := Finset.exists_mem_eq_sup' hJ_ne ω
  have hjStar_le_η : ω jStar ≤ η := (Finset.mem_filter.mp hjStar_mem).2.1
  have hcov_jStar : (1 - α_m) * ((∑ i : Fin n, wt i) + 1) ≤
      ∑ i : Fin n, wt i * (if ω i ≤ ω jStar then (1 : ℝ) else 0) := by
    refine le_trans hsum_ge (Finset.sum_le_sum fun i _ => ?_)
    by_cases hωi : ω i ≤ η
    · by_cases hwi : 0 < wt i
      · have hiJ : i ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hωi, hwi⟩
        have hle_j : ω i ≤ ω jStar := by
          rw [← hjStar_eq]
          exact Finset.le_sup' ω hiJ
        rw [ite_eq_left hωi, ite_eq_left hle_j]
      · have hwi0 : wt i = 0 := le_antisymm (not_lt.mp hwi) (hwt i)
        simp [hwi0]
    · rw [ite_eq_right hωi, mul_zero]
      exact mul_nonneg (hwt i) (by split_ifs <;> linarith)
  have hcal_le : calQuantileHi wt ω α_m ≤ ω jStar := by
    unfold calQuantileHi
    rw [ite_eq_right (ne_of_lt hα1)]
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨jStar, Finset.mem_univ jStar⟩
    dsimp only
    rw [dite_eq_left hne]
    refine le_trans (min_le_right _ _) ?_
    have hinf := Finset.inf'_le
      (fun j : Fin n =>
        if (1 - α_m) * ((∑ i : Fin n, wt i) + 1) ≤ ∑ i : Fin n, wt i * (if ω i ≤ ω j then 1 else 0)
        then ω j else 1)
      (Finset.mem_univ jStar)
    rwa [ite_eq_left hcov_jStar] at hinf
  linarith


end SolveAll.GroupLabelConditionalROCP

end

end Papers.group_rocp
