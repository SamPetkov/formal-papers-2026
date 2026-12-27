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

public import Papers.group_rocp.Part01

/-!
# Decision-Optimal Conformal Prediction Sets under Group-, Label-, and Localized-Conditional
Guarantees (Part 2)

Part 2 of 6 of the Lean 4 formalization of Hexagon `2612.01048v1`.
-/

namespace Papers.group_rocp

@[expose] public section

open scoped BigOperators

namespace SolveAll.GroupLabelConditionalROCP

lemma kernelRisk_fullSet {X Y A : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    [Fintype A] [Nonempty A] [DecidableEq Y] [DecidableEq A]
    (ℓ : A → Y → ℝ) (mode : RiskMode X)
    {P_X : X → ℝ} (hPX : IsProbDist P_X)
    {P_cond : X → Y → ℝ} (hPcond : ∀ x, IsProbDist (P_cond x)) :
    kernelRisk ℓ mode P_X P_cond (fullSetKernel ℓ) = Mmin ℓ := by
  unfold kernelRisk fullSetKernel
  have h1 : ∀ x : X, ∑ k : Anchor A Y,
    diracDist (anchorUniv ℓ) k * anchorRisk ℓ mode (P_cond x) x k =
      Mmin ℓ := fun x => by
    rw [sum_dirac_mul, anchorRisk_anchorUniv ℓ mode (hPcond x) x]
  simp_rw [h1, ← Finset.sum_mul, hPX.2, one_mul]

lemma kernelShortfall_fullSet {X Y A : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    [Fintype A] [Nonempty A] [DecidableEq Y] [DecidableEq A] {M : ℕ}
    (ℓ : A → Y → ℝ) (P_X : X → ℝ) (P_cond : X → Y → ℝ)
    (w : Fin M → X → Y → ℝ) (α : Fin M → ℝ) (m : Fin M) :
    kernelShortfall ℓ P_X P_cond w α (fullSetKernel ℓ) m = -α m * weightMass P_X P_cond w m := by
  rw [kernelShortfall_eq]
  unfold kernelCov fullSetKernel
  have h1 : ∀ x : X, ∑ k : Anchor A Y, diracDist (anchorUniv ℓ) k *
      covWeight P_cond w m x (sublevelSet ℓ k) = covWeight P_cond w m x Finset.univ := fun x => by
    rw [sum_dirac_mul, sublevelSet_anchorUniv]
  simp_rw [h1]
  rw [← weightMass_eq_sum_covWeight]
  ring

lemma kernelSetRisk_le_kernelRisk {X Y A : Type*} [Fintype X] [Fintype Y] [Fintype A] [Nonempty A]
    (ℓ : A → Y → ℝ) (mode : RiskMode X)
    {P_X : X → ℝ} (hPX : IsProbDist P_X) (P_cond : X → Y → ℝ)
    {π : X → Anchor A Y → ℝ} (hπ : IsAnchorKernel π) :
    kernelSetRisk ℓ mode P_X P_cond π ≤ kernelRisk ℓ mode P_X P_cond π := by
  unfold kernelSetRisk kernelRisk
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hPX.1 x)
  refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
    (setRisk_le_anchorRisk ℓ mode (P_cond x) x k) ((hπ x).1 k)

lemma kernelSetRisk_bounds {X Y A : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    [Fintype A] [Nonempty A]
    (ℓ : A → Y → ℝ) (hℓ : ∀ a y, 0 ≤ ℓ a y) (mode : RiskMode X)
    {P_X : X → ℝ} (hPX : IsProbDist P_X)
    {P_cond : X → Y → ℝ} (hPcond : ∀ x, IsProbDist (P_cond x))
    {π : X → Anchor A Y → ℝ} (hπ : IsAnchorKernel π) :
    0 ≤ kernelSetRisk ℓ mode P_X P_cond π ∧ kernelSetRisk ℓ mode P_X P_cond π ≤ Mmin ℓ := by
  constructor
  · unfold kernelSetRisk
    refine Finset.sum_nonneg fun x _ => mul_nonneg (hPX.1 x) ?_
    refine Finset.sum_nonneg fun k _ => mul_nonneg ((hπ x).1 k) ?_
    have hα := riskAlpha_bounds mode (hPcond x) x (sublevelSet ℓ k)
    exact (robustRisk_bounds ℓ hℓ (sublevelSet ℓ k) (sublevelSet_nonempty ℓ k) hα.1 hα.2).1
  · unfold kernelSetRisk
    calc
      ∑ x : X, P_X x * ∑ k : Anchor A Y, π x k * setRisk ℓ mode (P_cond x) x (sublevelSet ℓ k)
        ≤ ∑ x : X, P_X x * ∑ k : Anchor A Y, π x k * Mmin ℓ := by
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hPX.1 x)
          refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ ((hπ x).1 k)
          have hα := riskAlpha_bounds mode (hPcond x) x (sublevelSet ℓ k)
          exact (robustRisk_bounds ℓ hℓ (sublevelSet ℓ k) (sublevelSet_nonempty ℓ k) hα.1 hα.2).2
      _ = Mmin ℓ := by
          have h1 : ∀ x : X, ∑ k : Anchor A Y, π x k * Mmin ℓ = Mmin ℓ := fun x => by
            rw [← Finset.sum_mul, (hπ x).2, one_mul]
          simp_rw [h1, ← Finset.sum_mul, hPX.2, one_mul]

lemma kernelRisk_nonneg {X Y A : Type*} [Fintype X] [Fintype Y] [Fintype A]
    (ℓ : A → Y → ℝ) (hℓ : ∀ a y, 0 ≤ ℓ a y) (mode : RiskMode X)
    {P_X : X → ℝ} (hPX : IsProbDist P_X)
    {P_cond : X → Y → ℝ} (hPcond : ∀ x, IsProbDist (P_cond x))
    {π : X → Anchor A Y → ℝ} (hπ : IsAnchorKernel π) :
    0 ≤ kernelRisk ℓ mode P_X P_cond π := by
  unfold kernelRisk
  refine Finset.sum_nonneg fun x _ => mul_nonneg (hPX.1 x) ?_
  refine Finset.sum_nonneg fun k _ => mul_nonneg ((hπ x).1 k) ?_
  have hα := riskAlpha_bounds mode (hPcond x) x (sublevelSet ℓ k)
  exact robustLoss_nonneg ℓ hℓ (sublevelSet ℓ k) (sublevelSet_nonempty ℓ k) k.1 hα.1 hα.2

/-- Feasibility of a canonical-anchor kernel under all `M` weighted coverage constraints. -/
def IsFeasibleKernel {X Y A : Type*} [Fintype X] [Fintype Y] [Fintype A] {M : ℕ}
    (ℓ : A → Y → ℝ) (P_X : X → ℝ) (P_cond : X → Y → ℝ)
    (w : Fin M → X → Y → ℝ) (α : Fin M → ℝ) (π : X → Anchor A Y → ℝ) : Prop :=
  IsAnchorKernel π ∧ ∀ m : Fin M, kernelShortfall ℓ P_X P_cond w α π m ≤ 0

/-- Exact population risk optimum `OPT_rand(α)` over canonical-anchor kernels. -/
noncomputable def optRand {X Y A : Type*} [Fintype X] [Fintype Y] [Fintype A] {M : ℕ}
    (ℓ : A → Y → ℝ) (mode : RiskMode X) (P_X : X → ℝ) (P_cond : X → Y → ℝ)
    (w : Fin M → X → Y → ℝ) (α : Fin M → ℝ) : ℝ :=
  sInf {v | ∃ π, IsFeasibleKernel ℓ P_X P_cond w α π ∧ kernelRisk ℓ mode P_X P_cond π = v}

/-- Unrestricted population risk optimum over randomized kernels supported on ALL nonempty
subsets `2^Y \ {∅}` (cardinality `2^{|Y|} - 1`). -/
noncomputable def optRandAllSubsets {X Y A : Type*} [Fintype X] [Fintype Y] [Fintype A]
    [Nonempty A] {M : ℕ}
    (ℓ : A → Y → ℝ) (mode : RiskMode X) (P_X : X → ℝ) (P_cond : X → Y → ℝ)
    (w : Fin M → X → Y → ℝ) (α : Fin M → ℝ) : ℝ :=
  sInf {v | ∃ ρ : X → {S : Finset Y // S.Nonempty} → ℝ,
    (∀ x, IsProbDist (ρ x)) ∧
    (∀ m : Fin M, (1 - α m) * weightMass P_X P_cond w m ≤
      ∑ x : X, P_X x * ∑ S : {S : Finset Y // S.Nonempty}, ρ x S * covWeight P_cond w m x S.val) ∧
    (∑ x : X, P_X x * ∑ S : {S : Finset Y // S.Nonempty},
      ρ x S * setRisk ℓ mode (P_cond x) x S.val) = v}

open Classical in
lemma optRand_nonempty_bddBelow {X Y A : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    [Fintype A] [Nonempty A] {M : ℕ}
    (ℓ : A → Y → ℝ) (hℓ : ∀ a y, 0 ≤ ℓ a y) (mode : RiskMode X)
    {P_X : X → ℝ} (hPX : IsProbDist P_X)
    {P_cond : X → Y → ℝ} (hPcond : ∀ x, IsProbDist (P_cond x))
    {w : Fin M → X → Y → ℝ} (hw : ∀ m x y, 0 ≤ w m x y)
    {α : Fin M → ℝ} (hα : ∀ m, 0 ≤ α m) :
    let S := {v | ∃ π, IsFeasibleKernel ℓ P_X P_cond w α π ∧ kernelRisk ℓ mode P_X P_cond π = v}
    S.Nonempty ∧ BddBelow S := by
  refine ⟨⟨Mmin ℓ, fullSetKernel ℓ, ⟨isAnchorKernel_fullSet ℓ, fun m => ?_⟩,
      kernelRisk_fullSet ℓ mode hPX hPcond⟩, ⟨0, ?_⟩⟩
  · rw [kernelShortfall_fullSet]
    have hμ : 0 ≤ weightMass P_X P_cond w m :=
      Finset.sum_nonneg fun x _ => mul_nonneg (hPX.1 x)
        (Finset.sum_nonneg fun y _ => mul_nonneg (hw m x y) ((hPcond x).1 y))
    nlinarith [hα m]
  · rintro v ⟨π, ⟨hπ, _⟩, rfl⟩
    exact kernelRisk_nonneg ℓ hℓ mode hPX hPcond hπ

open Classical in
/-- **Lemma 2B: Exact Equality of Population Infima (`OPT_all_subsets = OPT_canonical_anchors`).**
Restricting from all `2^{|Y|} - 1` nonempty subsets to the `|A| · |Y|` canonical sublevel anchors
`K = A × Y` with paired-action risk incurs ZERO loss of optimality. -/
theorem optRandAllSubsets_eq_optRand {X Y A : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    [Fintype A] [Nonempty A] {M : ℕ}
    (ℓ : A → Y → ℝ) (hℓ : ∀ a y, 0 ≤ ℓ a y) (mode : RiskMode X)
    {P_X : X → ℝ} (hPX : IsProbDist P_X)
    {P_cond : X → Y → ℝ} (hPcond : ∀ x, IsProbDist (P_cond x))
    {w : Fin M → X → Y → ℝ} (hw : ∀ m x y, 0 ≤ w m x y)
    {α : Fin M → ℝ} (hα : ∀ m, 0 ≤ α m) :
    optRandAllSubsets ℓ mode P_X P_cond w α = optRand ℓ mode P_X P_cond w α := by
  set S_all := {v | ∃ ρ : X → {S : Finset Y // S.Nonempty} → ℝ,
    (∀ x, IsProbDist (ρ x)) ∧
    (∀ m : Fin M, (1 - α m) * weightMass P_X P_cond w m ≤
      ∑ x : X, P_X x * ∑ S : {S : Finset Y // S.Nonempty}, ρ x S * covWeight P_cond w m x S.val) ∧
    (∑ x : X, P_X x * ∑ S : {S : Finset Y // S.Nonempty},
      ρ x S * setRisk ℓ mode (P_cond x) x S.val) = v}
  set S_K := {v | ∃ π, IsFeasibleKernel ℓ P_X P_cond w α π ∧ kernelRisk ℓ mode P_X P_cond π = v}
  obtain ⟨hSK_ne, hSK_bdd⟩ := optRand_nonempty_bddBelow ℓ hℓ mode hPX hPcond hw hα
  have hSall_bdd : BddBelow S_all := by
    refine ⟨0, ?_⟩
    rintro v ⟨ρ, hρ, _, rfl⟩
    refine Finset.sum_nonneg fun x _ => mul_nonneg (hPX.1 x) ?_
    refine Finset.sum_nonneg fun S _ => mul_nonneg ((hρ x).1 S) ?_
    have hαr := riskAlpha_bounds mode (hPcond x) x S.val
    exact (robustRisk_bounds ℓ hℓ S.val S.property hαr.1 hαr.2).1
  apply le_antisymm
  · refine le_csInf hSK_ne ?_
    rintro v ⟨π, ⟨hπ, hfeas⟩, rfl⟩
    -- Push forward π onto {S // S.Nonempty} via k ↦ ⟨sublevelSet ℓ k, sublevelSet_nonempty ℓ k⟩
    let ρ : X → {S : Finset Y // S.Nonempty} → ℝ := fun x S =>
      ∑ k ∈ Finset.univ.filter (fun k : Anchor A Y =>
        (⟨sublevelSet ℓ k, sublevelSet_nonempty ℓ k⟩ : {S : Finset Y // S.Nonempty}) = S), π x k
    have hpush : ∀ (x : X) (f : {S : Finset Y // S.Nonempty} → ℝ),
        ∑ S : {S : Finset Y // S.Nonempty}, ρ x S * f S =
          ∑ k : Anchor A Y, π x k * f ⟨sublevelSet ℓ k, sublevelSet_nonempty ℓ k⟩ := by
      intro x f
      simp_rw [ρ, Finset.sum_mul]
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun k : Anchor A Y =>
          (⟨sublevelSet ℓ k, sublevelSet_nonempty ℓ k⟩ : {S : Finset Y // S.Nonempty}))
        (fun k _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun k hk => ?_
      rw [(Finset.mem_filter.mp hk).2]
    have hρ_prob : ∀ x, IsProbDist (ρ x) := fun x => by
      refine ⟨fun S => Finset.sum_nonneg fun k _ => (hπ x).1 k, ?_⟩
      have h := hpush x (fun _ => 1)
      simp only [mul_one] at h
      rw [h, (hπ x).2]
    have hρ_feas : ∀ m : Fin M, (1 - α m) * weightMass P_X P_cond w m ≤
        ∑ x : X, P_X x * ∑ S : {S : Finset Y // S.Nonempty}, ρ x S * covWeight P_cond w m x S.val :=
          by
      intro m
      have hm := hfeas m
      rw [kernelShortfall_eq] at hm
      have heq : ∀ x : X, ∑ S : {S : Finset Y // S.Nonempty}, ρ x S * covWeight P_cond w m x S.val =
          ∑ k : Anchor A Y, π x k * covWeight P_cond w m x (sublevelSet ℓ k) :=
        fun x => hpush x (fun S => covWeight P_cond w m x S.val)
      simp_rw [heq]
      unfold kernelCov at hm
      linarith
    have hmem :
      (∑ x : X, P_X x * ∑ S : {S : Finset Y // S.Nonempty},
      ρ x S * setRisk ℓ mode (P_cond x) x S.val) ∈ S_all :=
      ⟨ρ, hρ_prob, hρ_feas, rfl⟩
    have hle : ∑ x : X, P_X x * ∑ S : {S : Finset Y // S.Nonempty},
      ρ x S * setRisk ℓ mode (P_cond x) x S.val ≤
        kernelRisk ℓ mode P_X P_cond π := by
      have heq : ∀ x : X, ∑ S : {S : Finset Y // S.Nonempty},
        ρ x S * setRisk ℓ mode (P_cond x) x S.val =
          ∑ k : Anchor A Y, π x k * setRisk ℓ mode (P_cond x) x (sublevelSet ℓ k) :=
        fun x => hpush x (fun S => setRisk ℓ mode (P_cond x) x S.val)
      simp_rw [heq]
      exact kernelSetRisk_le_kernelRisk ℓ mode hPX P_cond hπ
    exact le_trans (csInf_le hSall_bdd hmem) hle
  · have hSall_ne : S_all.Nonempty := by
      obtain ⟨v, π, hfeas, rfl⟩ := hSK_ne
      -- Simply exhibit the full-set Dirac ρ
      let S_univ : {S : Finset Y // S.Nonempty} := ⟨Finset.univ, Finset.univ_nonempty⟩
      refine ⟨_, fun _ => diracDist S_univ, fun _ => isProbDist_dirac _, fun m => ?_, rfl⟩
      have h1 : ∀ x : X, ∑ S : {S : Finset Y // S.Nonempty},
        diracDist S_univ S * covWeight P_cond w m x S.val =
          covWeight P_cond w m x Finset.univ := fun x => sum_dirac_mul S_univ _
      simp_rw [h1, ← weightMass_eq_sum_covWeight]
      have hμ : 0 ≤ weightMass P_X P_cond w m :=
        Finset.sum_nonneg fun x _ => mul_nonneg (hPX.1 x)
          (Finset.sum_nonneg fun y _ => mul_nonneg (hw m x y) ((hPcond x).1 y))
      nlinarith [hα m]
    refine le_csInf hSall_ne ?_
    rintro v ⟨ρ, hρ, hfeas, rfl⟩
    -- For each (x, S), pick dominating anchor kStar x S via Lemma 2
    let kStar : X → {S : Finset Y // S.Nonempty} → Anchor A Y := fun x S =>
      (sublevelSet_dominance ℓ mode (hPcond x) (fun m y => w m x y) (fun m y =>
        hw m x y) x S.val S.property).choose
    have hkStar_spec : ∀ (x : X) (S : {S : Finset Y // S.Nonempty}),
        S.val ⊆ sublevelSet ℓ (kStar x S) ∧
        (∀ m : Fin M, ∑ y ∈ S.val, w m x y * P_cond x y ≤ ∑ y ∈ sublevelSet ℓ (kStar x S),
          w m x y * P_cond x y) ∧
        setRisk ℓ mode (P_cond x) x (sublevelSet ℓ (kStar x S)) ≤
          anchorRisk ℓ mode (P_cond x) x (kStar x S) ∧
        anchorRisk ℓ mode (P_cond x) x (kStar x S) ≤ setRisk ℓ mode (P_cond x) x S.val := fun x S =>
      (sublevelSet_dominance ℓ mode (hPcond x) (fun m y => w m x y) (fun m y =>
        hw m x y) x S.val S.property).choose_spec
    let π : X → Anchor A Y → ℝ := fun x k =>
      ∑ S ∈ Finset.univ.filter (fun S : {S : Finset Y // S.Nonempty} => kStar x S = k), ρ x S
    have hpush : ∀ (x : X) (f : Anchor A Y → ℝ),
        ∑ k : Anchor A Y, π x k * f k =
          ∑ S : {S : Finset Y // S.Nonempty}, ρ x S * f (kStar x S) := by
      intro x f
      simp_rw [π, Finset.sum_mul]
      rw [← Finset.sum_fiberwise_of_maps_to (g := kStar x) (fun S _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun S hS => ?_
      rw [(Finset.mem_filter.mp hS).2]
    have hπ_prob : IsAnchorKernel π := fun x => by
      refine ⟨fun k => Finset.sum_nonneg fun S _ => (hρ x).1 S, ?_⟩
      have h := hpush x (fun _ => 1)
      simp only [mul_one] at h
      rw [h, (hρ x).2]
    have hπ_feas : ∀ m : Fin M, kernelShortfall ℓ P_X P_cond w α π m ≤ 0 := by
      intro m
      rw [kernelShortfall_eq]
      have hm := hfeas m
      have hcov_ge : ∑ x : X, P_X x * ∑ S : {S : Finset Y // S.Nonempty},
        ρ x S * covWeight P_cond w m x S.val ≤
          kernelCov ℓ P_X P_cond w π m := by
        unfold kernelCov
        refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hPX.1 x)
        rw [hpush x (fun k => covWeight P_cond w m x (sublevelSet ℓ k))]
        refine Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left ?_ ((hρ x).1 S)
        exact (hkStar_spec x S).2.1 m
      linarith
    have hrisk_le : kernelRisk ℓ mode P_X P_cond π ≤
        ∑ x : X, P_X x * ∑ S : {S : Finset Y // S.Nonempty},
          ρ x S * setRisk ℓ mode (P_cond x) x S.val := by
      unfold kernelRisk
      refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hPX.1 x)
      rw [hpush x (fun k => anchorRisk ℓ mode (P_cond x) x k)]
      refine Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left ?_ ((hρ x).1 S)
      exact (hkStar_spec x S).2.2.2
    exact le_trans (csInf_le hSK_bdd ⟨π, ⟨hπ_prob, hπ_feas⟩, rfl⟩) hrisk_le

/-- Pointwise Lagrangian at covariate `x` and anchor `k` for dual vector `ν`. -/
noncomputable def pointwiseLag {X Y A : Type*} [Fintype Y] {M : ℕ}
    (ℓ : A → Y → ℝ) (mode : RiskMode X) (P_cond : X → Y → ℝ)
    (w : Fin M → X → Y → ℝ) (α : Fin M → ℝ) (ν : Fin M → ℝ) (x : X) (k : Anchor A Y) : ℝ :=
  anchorRisk ℓ mode (P_cond x) x k +
    ∑ m : Fin M, ν m * (targetRHS P_cond w α m x - covWeight P_cond w m x (sublevelSet ℓ k))

/-- Lagrangian dual objective `Φ(ν) = E_X[min_{k ∈ K} L(X, k; ν)]`. -/
noncomputable def dualObj {X Y A : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    [Fintype A] [Nonempty A] {M : ℕ}
    (ℓ : A → Y → ℝ) (mode : RiskMode X) (P_X : X → ℝ) (P_cond : X → Y → ℝ)
    (w : Fin M → X → Y → ℝ) (α : Fin M → ℝ) (ν : Fin M → ℝ) : ℝ :=
  ∑ x : X, P_X x * Finset.univ.inf' Finset.univ_nonempty (pointwiseLag ℓ mode P_cond w α ν x)

lemma lagrangian_identity {X Y A : Type*} [Fintype X] [Fintype Y] [Fintype A] {M : ℕ}
    (ℓ : A → Y → ℝ) (mode : RiskMode X) (P_X : X → ℝ) (P_cond : X → Y → ℝ)
    (w : Fin M → X → Y → ℝ) (α : Fin M → ℝ) (ν : Fin M → ℝ)
    {π : X → Anchor A Y → ℝ} (hπ : IsAnchorKernel π) :
    ∑ x : X, P_X x * ∑ k : Anchor A Y, π x k * pointwiseLag ℓ mode P_cond w α ν x k =
      kernelRisk ℓ mode P_X P_cond π +
        ∑ m : Fin M, ν m * kernelShortfall ℓ P_X P_cond w α π m := by
  unfold pointwiseLag kernelRisk kernelShortfall
  have h1 : ∀ x : X, ∑ k : Anchor A Y, π x k *
      (anchorRisk ℓ mode (P_cond x) x k +
        ∑ m : Fin M, ν m * (targetRHS P_cond w α m x - covWeight P_cond w m x (sublevelSet ℓ k))) =
      (∑ k : Anchor A Y, π x k * anchorRisk ℓ mode (P_cond x) x k) +
      ∑ m : Fin M, ν m * (targetRHS P_cond w α m x -
        ∑ k : Anchor A Y, π x k * covWeight P_cond w m x (sublevelSet ℓ k)) := by
    intro x
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hinner : ∑ k : Anchor A Y, π x k * (ν m * (targetRHS P_cond w α m x -
        covWeight P_cond w m x (sublevelSet ℓ k))) =
        ν m * ((∑ k : Anchor A Y, π x k) * targetRHS P_cond w α m x -
          ∑ k : Anchor A Y, π x k * covWeight P_cond w m x (sublevelSet ℓ k)) := by
      rw [Finset.sum_mul, mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hinner, (hπ x).2, one_mul]
  simp_rw [h1, mul_add]
  rw [Finset.sum_add_distrib]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  refine Finset.sum_congr rfl fun x _ => by ring

/-- Weak duality: `Φ(ν) ≤ R(π) + ⟨ν, g(π)⟩` for EVERY anchor kernel `π` and EVERY `ν`. -/
lemma dualObj_le_lagrangian {X Y A : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    [Fintype A] [Nonempty A] {M : ℕ}
    (ℓ : A → Y → ℝ) (mode : RiskMode X)
    {P_X : X → ℝ} (hPX : IsProbDist P_X) (P_cond : X → Y → ℝ)
    (w : Fin M → X → Y → ℝ) (α : Fin M → ℝ) (ν : Fin M → ℝ)
    {π : X → Anchor A Y → ℝ} (hπ : IsAnchorKernel π) :
    dualObj ℓ mode P_X P_cond w α ν ≤
      kernelRisk ℓ mode P_X P_cond π +
        ∑ m : Fin M, ν m * kernelShortfall ℓ P_X P_cond w α π m := by
  rw [← lagrangian_identity ℓ mode P_X P_cond w α ν hπ]
  unfold dualObj
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hPX.1 x)
  calc
    Finset.univ.inf' Finset.univ_nonempty (pointwiseLag ℓ mode P_cond w α ν x)
      = (∑ k : Anchor A Y, π x k) *
          Finset.univ.inf' Finset.univ_nonempty (pointwiseLag ℓ mode P_cond w α ν x) := by
            rw [(hπ x).2, one_mul]
    _ = ∑ k : Anchor A Y, π x k *
          Finset.univ.inf' Finset.univ_nonempty (pointwiseLag ℓ mode P_cond w α ν x) :=
            Finset.sum_mul _ _ _
    _ ≤ ∑ k : Anchor A Y, π x k * pointwiseLag ℓ mode P_cond w α ν x k :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
            (Finset.inf'_le (pointwiseLag ℓ mode P_cond w α ν x) (Finset.mem_univ k)) ((hπ x).1 k)

lemma weak_duality {X Y A : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    [Fintype A] [Nonempty A] {M : ℕ}
    (ℓ : A → Y → ℝ) (hℓ : ∀ a y, 0 ≤ ℓ a y) (mode : RiskMode X)
    {P_X : X → ℝ} (hPX : IsProbDist P_X)
    {P_cond : X → Y → ℝ} (hPcond : ∀ x, IsProbDist (P_cond x))
    {w : Fin M → X → Y → ℝ} (hw : ∀ m x y, 0 ≤ w m x y)
    {α : Fin M → ℝ} (hα : ∀ m, 0 ≤ α m)
    {ν : Fin M → ℝ} (hν : ∀ m, 0 ≤ ν m) :
    dualObj ℓ mode P_X P_cond w α ν ≤ optRand ℓ mode P_X P_cond w α := by
  obtain ⟨hne, _⟩ := optRand_nonempty_bddBelow ℓ hℓ mode hPX hPcond hw hα
  refine le_csInf hne ?_
  rintro v ⟨π, ⟨hπ, hfeas⟩, rfl⟩
  have h1 := dualObj_le_lagrangian ℓ mode hPX P_cond w α ν hπ
  have h2 : ∑ m : Fin M, ν m * kernelShortfall ℓ P_X P_cond w α π m ≤ 0 :=
    Finset.sum_nonpos fun m _ => mul_nonpos_of_nonneg_of_nonpos (hν m) (hfeas m)
  linarith

lemma kernelShortfall_zero_of_weightMass_zero {X Y A :
  Type*} [Fintype X] [Fintype Y] [Fintype A] {M : ℕ}
    (ℓ : A → Y → ℝ) {P_X : X → ℝ} (hPX : IsProbDist P_X)
    {P_cond : X → Y → ℝ} (hPcond : ∀ x, IsProbDist (P_cond x))
    {w : Fin M → X → Y → ℝ} (hw : ∀ m x y, 0 ≤ w m x y)
    (α : Fin M → ℝ) {π : X → Anchor A Y → ℝ} (hπ : IsAnchorKernel π)
    {m : Fin M} (hμ0 : weightMass P_X P_cond w m = 0) :
    kernelShortfall ℓ P_X P_cond w α π m = 0 := by
  rw [kernelShortfall_eq, hμ0, mul_zero, zero_sub, neg_eq_zero]
  have hterm : ∀ x : X, P_X x * covWeight P_cond w m x Finset.univ = 0 := by
    intro x
    have hnn : ∀ x' : X, 0 ≤ P_X x' * covWeight P_cond w m x' Finset.univ := fun x' =>
      mul_nonneg (hPX.1 x') (Finset.sum_nonneg fun y _ => mul_nonneg (hw m x' y) ((hPcond x').1 y))
    have hle : P_X x * covWeight P_cond w m x Finset.univ ≤ weightMass P_X P_cond w m :=
      Finset.single_le_sum (fun x' _ => hnn x') (Finset.mem_univ x)
    linarith [hnn x]
  unfold kernelCov
  refine Finset.sum_eq_zero fun x _ => ?_
  have hx0 : 0 ≤ P_X x * ∑ k : Anchor A Y, π x k * covWeight P_cond w m x (sublevelSet ℓ k) :=
    mul_nonneg (hPX.1 x) (Finset.sum_nonneg fun k _ => mul_nonneg ((hπ x).1 k)
      (Finset.sum_nonneg fun y _ => mul_nonneg (hw m x y) ((hPcond x).1 y)))
  have hxle : P_X x * ∑ k : Anchor A Y, π x k * covWeight P_cond w m x (sublevelSet ℓ k) ≤
      P_X x * covWeight P_cond w m x Finset.univ := by
    refine mul_le_mul_of_nonneg_left ?_ (hPX.1 x)
    calc
      ∑ k : Anchor A Y, π x k * covWeight P_cond w m x (sublevelSet ℓ k)
        ≤ ∑ k : Anchor A Y, π x k * covWeight P_cond w m x Finset.univ := by
          refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ ((hπ x).1 k)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun y _ _ => mul_nonneg (hw m x y) ((hPcond x).1 y)
      _ = covWeight P_cond w m x Finset.univ := by rw [← Finset.sum_mul, (hπ x).2, one_mul]
  linarith [hterm x]

open Classical in
/-- **Lemma 3(1): Population Strong LP Duality & Dual Attainment.**
There exists `ν* ∈ ℝ_+^M` (with `ν*_m = 0` whenever `μ_m = 0`) attaining
`Φ(ν*) = OPT_rand(α) = max_{ν ≥ 0} Φ(ν) ∈ [0, M_min]`. -/
theorem strong_duality {X Y A : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    [Fintype A] [Nonempty A] {M : ℕ}
    (ℓ : A → Y → ℝ) (hℓ : ∀ a y, 0 ≤ ℓ a y) (mode : RiskMode X)
    {P_X : X → ℝ} (hPX : IsProbDist P_X)
    {P_cond : X → Y → ℝ} (hPcond : ∀ x, IsProbDist (P_cond x))
    {w : Fin M → X → Y → ℝ} (hw : ∀ m x y, 0 ≤ w m x y)
    {α : Fin M → ℝ} (hα : ∀ m, 0 < α m) :
    ∃ νStar : Fin M → ℝ,
      (∀ m, 0 ≤ νStar m) ∧
      (∀ m, weightMass P_X P_cond w m = 0 → νStar m = 0) ∧
      dualObj ℓ mode P_X P_cond w α νStar = optRand ℓ mode P_X P_cond w α ∧
      (∀ ν : Fin M → ℝ, (∀ m, 0 ≤ ν m) →
        dualObj ℓ mode P_X P_cond w α ν ≤ optRand ℓ mode P_X P_cond w α) := by
  have hα0 : ∀ m, 0 ≤ α m := fun m => le_of_lt (hα m)
  set vStar := optRand ℓ mode P_X P_cond w α
  have hweak : ∀ ν : Fin M → ℝ, (∀ m, 0 ≤ ν m) →
      dualObj ℓ mode P_X P_cond w α ν ≤ vStar :=
    fun ν hν => weak_duality ℓ hℓ mode hPX hPcond hw hα0 hν
  -- Active constraint indices I_+ = {m | 0 < μ_m}
  let Ipos : Finset (Fin M) := Finset.univ.filter (fun m => 0 < weightMass P_X P_cond w m)
  have hμ_nonneg : ∀ m : Fin M, 0 ≤ weightMass P_X P_cond w m := fun m =>
    Finset.sum_nonneg fun x _ => mul_nonneg (hPX.1 x)
      (Finset.sum_nonneg fun y _ => mul_nonneg (hw m x y) ((hPcond x).1 y))
  by_cases hIempty : Ipos = ∅
  · -- All constraints have μ_m = 0, so ν* = 0 attains OPT_rand
    refine ⟨0, fun _ => le_rfl, fun _ _ => rfl, ?_, hweak⟩
    apply le_antisymm (hweak 0 fun _ => le_rfl)
    -- Construct best-response kernel π₀ for ν = 0
    let k0 : X → Anchor A Y := fun x =>
      (Finset.exists_mem_eq_inf' Finset.univ_nonempty (pointwiseLag ℓ mode P_cond w α 0 x)).choose
    have hk0 : ∀ x, pointwiseLag ℓ mode P_cond w α 0 x (k0 x) =
        Finset.univ.inf' Finset.univ_nonempty (pointwiseLag ℓ mode P_cond w α 0 x) := fun x =>
      (Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (pointwiseLag ℓ mode P_cond w α 0 x)).choose_spec.2.symm
    let π0 : X → Anchor A Y → ℝ := fun x => diracDist (k0 x)
    have hπ0 : IsAnchorKernel π0 := fun x => isProbDist_dirac (k0 x)
    have hfeas0 : IsFeasibleKernel ℓ P_X P_cond w α π0 := by
      refine ⟨hπ0, fun m => ?_⟩
      have hm0 : weightMass P_X P_cond w m = 0 := by
        by_contra hne
        have hpos : 0 < weightMass P_X P_cond w m := lt_of_le_of_ne (hμ_nonneg m) (Ne.symm hne)
        have hmem : m ∈ Ipos := Finset.mem_filter.mpr ⟨Finset.mem_univ m, hpos⟩
        rw [hIempty] at hmem
        exact Finset.notMem_empty m hmem
      rw [kernelShortfall_zero_of_weightMass_zero ℓ hPX hPcond hw α hπ0 hm0]
    have hdual_eq : dualObj ℓ mode P_X P_cond w α 0 = kernelRisk ℓ mode P_X P_cond π0 := by
      have h1 := lagrangian_identity ℓ mode P_X P_cond w α 0 hπ0
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at h1
      rw [← h1]
      unfold dualObj
      refine Finset.sum_congr rfl fun x _ => ?_
      congr 1
      dsimp only [π0]
      rw [sum_dirac_mul, hk0 x]
    rw [hdual_eq]
    exact csInf_le (optRand_nonempty_bddBelow ℓ hℓ mode hPX hPcond hw hα0).2 ⟨π0, hfeas0, rfl⟩
  · -- Nonempty active set Ipos: embed into Fin (d + 1) → ℝ where d = Ipos.card
    let d : ℕ := Ipos.card
    let e : Fin d ≃ {m : Fin M // m ∈ Ipos} :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe Ipos)).symm
    let idx : Fin d → Fin M := fun j => (e j).val
    have hidx_pos : ∀ j : Fin d, 0 < weightMass P_X P_cond w (idx j) :=
      fun j => (Finset.mem_filter.mp (e j).property).2
    -- Map a kernel π to its moment vector in Fin (d + 1) → ℝ:
    -- coordinate 0 is R(π), coordinate j.succ is g_{idx j}(π)
    let moment : (X → Anchor A Y → ℝ) → (Fin (d + 1) → ℝ) := fun π =>
      Fin.cons (kernelRisk ℓ mode P_X P_cond π)
        (fun j : Fin d => kernelShortfall ℓ P_X P_cond w α π (idx j))
    let C₁ : Set (Fin (d + 1) → ℝ) :=
      {z | ∃ π, IsAnchorKernel π ∧ ∀ i : Fin (d + 1), moment π i ≤ z i}
    let C₂ : Set (Fin (d + 1) → ℝ) :=
      {z | z 0 < vStar ∧ ∀ j : Fin d, z j.succ < 0}
    have hC₁_ne : C₁.Nonempty :=
      ⟨moment (fullSetKernel ℓ), fullSetKernel ℓ, isAnchorKernel_fullSet ℓ, fun _ => le_rfl⟩
    have hC₂_ne : C₂.Nonempty :=
      ⟨Fin.cons (vStar - 1) (fun _ => -1), by simp [C₂]⟩
    have hC₁_conv : Convex ℝ C₁ := by
      rintro z₁ ⟨π₁, hπ₁, hz₁⟩ z₂ ⟨π₂, hπ₂, hz₂⟩ a b ha hb hab
      let π : X → Anchor A Y → ℝ := fun x k => a * π₁ x k + b * π₂ x k
      refine ⟨π, fun x => ⟨fun k => by nlinarith [(hπ₁ x).1 k, (hπ₂ x).1 k], ?_⟩, fun i => ?_⟩
      · dsimp only [π]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, (hπ₁ x).2, (hπ₂ x).2]
        linarith
      · refine Fin.cases ?_ (fun j => ?_) i
        · have hR : kernelRisk ℓ mode P_X P_cond π =
              a * kernelRisk ℓ mode P_X P_cond π₁ + b * kernelRisk ℓ mode P_X P_cond π₂ := by
            unfold kernelRisk
            simp_rw [π, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum,
              mul_add, Finset.sum_add_distrib]
            congr 1 <;> (rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring)
          have h0₁ : moment π₁ 0 ≤ z₁ 0 := hz₁ 0
          have h0₂ : moment π₂ 0 ≤ z₂ 0 := hz₂ 0
          simp only [moment, Fin.cons_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0₁ h0₂ ⊢
          rw [hR]
          nlinarith
        · have hg : kernelShortfall ℓ P_X P_cond w α π (idx j) =
              a * kernelShortfall ℓ P_X P_cond w α π₁ (idx j) +
              b * kernelShortfall ℓ P_X P_cond w α π₂ (idx j) := by
            rw [kernelShortfall_eq, kernelShortfall_eq, kernelShortfall_eq]
            have hcov : kernelCov ℓ P_X P_cond w π (idx j) =
                a * kernelCov ℓ P_X P_cond w π₁ (idx j) +
                b * kernelCov ℓ P_X P_cond w π₂ (idx j) := by
              unfold kernelCov
              simp_rw [π, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum,
                mul_add, Finset.sum_add_distrib]
              congr 1 <;> (rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring)
            rw [hcov]
            calc
              (1 - α (idx j)) * weightMass P_X P_cond w (idx j) -
                (a * kernelCov ℓ P_X P_cond w π₁ (idx j) + b * kernelCov ℓ P_X P_cond w π₂ (idx j))
                = (a + b) * ((1 - α (idx j)) * weightMass P_X P_cond w (idx j)) -
                  (a * kernelCov ℓ P_X P_cond w π₁ (idx j) +
                    b * kernelCov ℓ P_X P_cond w π₂ (idx j)) := by
                    rw [hab, one_mul]
              _ = a * ((1 - α (idx j)) * weightMass P_X P_cond w (idx j) -
                    kernelCov ℓ P_X P_cond w π₁ (idx j)) +
                  b * ((1 - α (idx j)) * weightMass P_X P_cond w (idx j) -
                    kernelCov ℓ P_X P_cond w π₂ (idx j)) := by ring
          have hj₁ := hz₁ j.succ
          have hj₂ := hz₂ j.succ
          simp only [moment, Fin.cons_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj₁ hj₂ ⊢
          rw [hg]
          nlinarith
    have hC₂_conv : Convex ℝ C₂ := by
      rintro z₁ ⟨hz₁0, hz₁s⟩ z₂ ⟨hz₂0, hz₂s⟩ a b ha hb hab
      refine ⟨?_, fun j => ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases ha0 : a = 0
        · subst ha0; simp only [zero_add] at hab; subst hab; linarith
        · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          have h1 : a * z₁ 0 < a * vStar := mul_lt_mul_of_pos_left hz₁0 ha_pos
          have h2 : b * z₂ 0 ≤ b * vStar := mul_le_mul_of_nonneg_left (le_of_lt hz₂0) hb
          have h3 : a * vStar + b * vStar = vStar := by rw [← add_mul, hab, one_mul]
          linarith
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have h1j := hz₁s j
        have h2j := hz₂s j
        by_cases ha0 : a = 0
        · subst ha0; simp only [zero_add] at hab; subst hab; linarith
        · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          have h1 : a * z₁ j.succ < 0 := mul_neg_of_pos_of_neg ha_pos h1j
          have h2 : b * z₂ j.succ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb (le_of_lt h2j)
          linarith
    have hC₂_open : IsOpen C₂ := by
      have h0 : IsOpen {z : Fin (d + 1) → ℝ | z 0 < vStar} :=
        isOpen_lt (continuous_apply 0) continuous_const
      have hs : IsOpen (⋂ j : Fin d, {z : Fin (d + 1) → ℝ | z j.succ < 0}) :=
        isOpen_iInter_of_finite fun j => isOpen_lt (continuous_apply j.succ) continuous_const
      convert h0.inter hs using 1
      ext z
      simp [C₂]
    have hdisj : Disjoint C₁ C₂ := by
      rw [Set.disjoint_left]
      rintro z ⟨π, hπ, hz₁⟩ ⟨hz₂0, hz₂s⟩
      have hfeas : IsFeasibleKernel ℓ P_X P_cond w α π := by
        refine ⟨hπ, fun m => ?_⟩
        by_cases hm : 0 < weightMass P_X P_cond w m
        · have hmI : m ∈ Ipos := Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩
          let j : Fin d := e.symm ⟨m, hmI⟩
          have hidxj : idx j = m := by simp [idx, j]
          have hle := hz₁ j.succ
          simp only [moment, Fin.cons_succ, hidxj] at hle
          linarith [hz₂s j]
        · have hm0 : weightMass P_X P_cond w m = 0 := le_antisymm (not_lt.mp hm) (hμ_nonneg m)
          rw [kernelShortfall_zero_of_weightMass_zero ℓ hPX hPcond hw α hπ hm0]
      have hopt_le : vStar ≤ kernelRisk ℓ mode P_X P_cond π :=
        csInf_le (optRand_nonempty_bddBelow ℓ hℓ mode hPX hPcond hw hα0).2 ⟨π, hfeas, rfl⟩
      have h0 := hz₁ 0
      simp only [moment, Fin.cons_zero] at h0
      linarith
    obtain ⟨lam, c, hlam_ne, hsep₁, hsep₂⟩ :=
      convex_separation_open hC₁_ne hC₂_ne hC₁_conv hC₂_conv hC₂_open hdisj
    -- Step A: All coordinates of lam are nonnegative
    have hlam_nonneg : ∀ i : Fin (d + 1), 0 ≤ lam i := by
      intro i
      by_contra hlt
      push Not at hlt
      let z0 := moment (fullSetKernel ℓ)
      let t : ℝ := max 0 ((c - vecDot lam z0 - 1) / lam i) + 1
      have ht0 : 0 ≤ t := by positivity
      let z : Fin (d + 1) → ℝ := fun k => z0 k + if k = i then t else 0
      have hzC₁ : z ∈ C₁ := ⟨fullSetKernel ℓ, isAnchorKernel_fullSet ℓ, fun k => by
        dsimp only [z]; split_ifs <;> linarith⟩
      have hdot : vecDot lam z = vecDot lam z0 + lam i * t := by
        unfold vecDot
        simp_rw [z, mul_add, Finset.sum_add_distrib]
        congr 1
        simp
      have hge := hsep₁ z hzC₁
      have ht_big : (c - vecDot lam z0 - 1) / lam i < t :=
        lt_of_le_of_lt (le_max_right _ _) (by linarith)
      have hprod : lam i * t < c - vecDot lam z0 - 1 := by
        have := (div_lt_iff_of_neg hlt).mp ht_big
        linarith
      linarith
    -- Step B: lam 0 * vStar ≤ c
    have hlam0_vStar : lam 0 * vStar ≤ c := by
      by_contra hgt
      push Not at hgt
      let S_lam : ℝ := ∑ i : Fin (d + 1), lam i
      have hS_pos : 0 < S_lam := by
        have hnn : ∀ i, 0 ≤ lam i := hlam_nonneg
        by_contra hle
        push Not at hle
        have hzero : lam = 0 := by
          funext i
          have hle_i : lam i ≤ S_lam :=
            Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
          simp only [Pi.zero_apply]
          linarith [hnn i]
        exact hlam_ne hzero
      have hnum : 0 < lam 0 * vStar - c := by linarith
      let δ : ℝ := (lam 0 * vStar - c) / (2 * S_lam)
      have hδ : 0 < δ := by positivity
      let zδ : Fin (d + 1) → ℝ := Fin.cons (vStar - δ) (fun _ => -δ)
      have hzδ : zδ ∈ C₂ := ⟨by simp [zδ]; linarith, fun j => by simp [zδ]; linarith⟩
      have hlt := hsep₂ zδ hzδ
      have hdot : vecDot lam zδ = lam 0 * vStar - δ * S_lam := by
        unfold vecDot S_lam
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp only [zδ, Fin.cons_zero, Fin.cons_succ]
        have htail : ∑ j : Fin d, lam j.succ * (-δ) = -(δ * ∑ j : Fin d, lam j.succ) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [htail]
        ring
      have hδS : δ * S_lam = (lam 0 * vStar - c) / 2 := by
        dsimp only [δ]
        have hS0 : S_lam ≠ 0 := ne_of_gt hS_pos
        field_simp
      linarith
    -- Step C: lam 0 > 0 by Slater point fullSetKernel ℓ
    have hlam0_pos : 0 < lam 0 := by
      by_contra hle
      have hlam0_eq : lam 0 = 0 := le_antisymm (not_lt.mp hle) (hlam_nonneg 0)
      have hc0 : 0 ≤ c := by rw [hlam0_eq, zero_mul] at hlam0_vStar; exact hlam0_vStar
      have hslater := hsep₁ (moment (fullSetKernel ℓ))
        ⟨fullSetKernel ℓ, isAnchorKernel_fullSet ℓ, fun _ => le_rfl⟩
      have hdot : vecDot lam (moment (fullSetKernel ℓ)) =
          -∑ j : Fin d, lam j.succ * (α (idx j) * weightMass P_X P_cond w (idx j)) := by
        unfold vecDot
        rw [Fin.sum_univ_succ]
        simp only [moment, Fin.cons_zero, Fin.cons_succ, hlam0_eq, zero_mul, zero_add]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [kernelShortfall_fullSet]
        ring
      have hex_pos : ∃ j : Fin d, 0 < lam j.succ := by
        by_contra hall
        push Not at hall
        apply hlam_ne
        funext i
        refine Fin.cases hlam0_eq (fun j => le_antisymm (hall j) (hlam_nonneg j.succ)) i
      obtain ⟨j₀, hj₀⟩ := hex_pos
      have hsum_pos : 0 < ∑ j : Fin d,
        lam j.succ * (α (idx j) * weightMass P_X P_cond w (idx j)) := by
        have hterm_pos : 0 < lam j₀.succ * (α (idx j₀) * weightMass P_X P_cond w (idx j₀)) :=
          mul_pos hj₀ (mul_pos (hα (idx j₀)) (hidx_pos j₀))
        have hle_sum : lam j₀.succ * (α (idx j₀) * weightMass P_X P_cond w (idx j₀)) ≤
            ∑ j : Fin d, lam j.succ * (α (idx j) * weightMass P_X P_cond w (idx j)) :=
          Finset.single_le_sum
            (fun j _ =>
              mul_nonneg (hlam_nonneg j.succ) (mul_nonneg (hα0 (idx j)) (hμ_nonneg (idx j))))
            (Finset.mem_univ j₀)
        linarith
      linarith
    -- Step D: Define νStar_m = lam_{j.succ} / lam 0 for m = idx j ∈ Ipos, else 0
    let νStar : Fin M → ℝ := fun m =>
      if hm : m ∈ Ipos then lam (e.symm ⟨m, hm⟩).succ / lam 0 else 0
    refine ⟨νStar, ?_, ?_, ?_, hweak⟩
    · intro m
      dsimp only [νStar]
      split_ifs
      · exact div_nonneg (hlam_nonneg _) (le_of_lt hlam0_pos)
      · exact le_rfl
    · intro m hm0
      dsimp only [νStar]
      have hnot : m ∉ Ipos := by
        intro hmem
        have := (Finset.mem_filter.mp hmem).2
        linarith
      rw [dite_eq_right hnot]
    · apply le_antisymm (hweak νStar (fun m => by
        dsimp only [νStar]; split_ifs
        · exact div_nonneg (hlam_nonneg _) (le_of_lt hlam0_pos)
        · exact le_rfl))
      -- Choose best-response kernel π* for νStar
      let kStar : X → Anchor A Y := fun x =>
        (Finset.exists_mem_eq_inf' Finset.univ_nonempty
          (pointwiseLag ℓ mode P_cond w α νStar x)).choose
      have hkStar : ∀ x, pointwiseLag ℓ mode P_cond w α νStar x (kStar x) =
          Finset.univ.inf' Finset.univ_nonempty (pointwiseLag ℓ mode P_cond w α νStar x) := fun x =>
        (Finset.exists_mem_eq_inf' Finset.univ_nonempty
          (pointwiseLag ℓ mode P_cond w α νStar x)).choose_spec.2.symm
      let πStar : X → Anchor A Y → ℝ := fun x => diracDist (kStar x)
      have hπStar : IsAnchorKernel πStar := fun x => isProbDist_dirac (kStar x)
      have hdual_eq : dualObj ℓ mode P_X P_cond w α νStar =
          kernelRisk ℓ mode P_X P_cond πStar +
            ∑ m : Fin M, νStar m * kernelShortfall ℓ P_X P_cond w α πStar m := by
        rw [← lagrangian_identity ℓ mode P_X P_cond w α νStar hπStar]
        unfold dualObj
        refine Finset.sum_congr rfl fun x _ => ?_
        congr 1
        dsimp only [πStar]
        rw [sum_dirac_mul, hkStar x]
      have hsum_eq : ∑ m : Fin M, νStar m * kernelShortfall ℓ P_X P_cond w α πStar m =
          (∑ j : Fin d, lam j.succ * kernelShortfall ℓ P_X P_cond w α πStar (idx j)) / lam 0 := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        have hfilter : ∑ m : Fin M, νStar m * kernelShortfall ℓ P_X P_cond w α πStar m =
            ∑ m ∈ Ipos, νStar m * kernelShortfall ℓ P_X P_cond w α πStar m := by
          symm
          refine Finset.sum_subset (Finset.subset_univ Ipos) fun m _ hnot => ?_
          simp only [νStar, dite_eq_right hnot, zero_mul]
        rw [hfilter, ← Finset.sum_attach Ipos]
        refine Fintype.sum_equiv e.symm _ _ fun ⟨m, hm⟩ => ?_
        simp only [νStar, dite_eq_left hm, idx, Equiv.apply_symm_apply]
        ring
      have hsep_π := hsep₁ (moment πStar) ⟨πStar, hπStar, fun _ => le_rfl⟩
      have hdot_π : vecDot lam (moment πStar) =
          lam 0 * kernelRisk ℓ mode P_X P_cond πStar +
            ∑ j : Fin d, lam j.succ * kernelShortfall ℓ P_X P_cond w α πStar (idx j) := by
        unfold vecDot
        rw [Fin.sum_univ_succ]
        simp [moment]
      rw [hdual_eq, hsum_eq]
      have h1 : vStar * lam 0 ≤ lam 0 * kernelRisk ℓ mode P_X P_cond πStar +
          ∑ j : Fin d, lam j.succ * kernelShortfall ℓ P_X P_cond w α πStar (idx j) := by
        linarith
      have h2 := (le_div_iff₀ hlam0_pos).mpr h1
      have hlam0_ne : lam 0 ≠ 0 := ne_of_gt hlam0_pos
      have h3 : (lam 0 * kernelRisk ℓ mode P_X P_cond πStar +
          ∑ j : Fin d, lam j.succ * kernelShortfall ℓ P_X P_cond w α πStar (idx j)) / lam 0 =
          kernelRisk ℓ mode P_X P_cond πStar +
          (∑ j : Fin d, lam j.succ * kernelShortfall ℓ P_X P_cond w α πStar (idx j)) / lam 0 := by
        field_simp
      rwa [h3] at h2

open Classical in
/-- **Lemma 3(2): Explicit Slater Dual Box Bound.**
Every dual maximizer `ν* ≥ 0` satisfies `∑_m ν*_m α_m μ_m ≤ M_min - OPT_rand(α)`
and hence `ν*_m ≤ M_min / (α_m μ_m)` for every `m` with `μ_m > 0`. -/
theorem slater_dual_bound {X Y A : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    [Fintype A] [Nonempty A] {M : ℕ}
    (ℓ : A → Y → ℝ) (hℓ : ∀ a y, 0 ≤ ℓ a y) (mode : RiskMode X)
    {P_X : X → ℝ} (hPX : IsProbDist P_X)
    {P_cond : X → Y → ℝ} (hPcond : ∀ x, IsProbDist (P_cond x))
    {w : Fin M → X → Y → ℝ} (hw : ∀ m x y, 0 ≤ w m x y)
    {α : Fin M → ℝ} (hα : ∀ m, 0 < α m)
    {νStar : Fin M → ℝ} (hν0 : ∀ m, 0 ≤ νStar m)
    (hνopt : dualObj ℓ mode P_X P_cond w α νStar = optRand ℓ mode P_X P_cond w α) :
    (∑ m : Fin M, νStar m * α m * weightMass P_X P_cond w m ≤
      Mmin ℓ - optRand ℓ mode P_X P_cond w α) ∧
    (∀ m : Fin M, 0 < weightMass P_X P_cond w m →
      νStar m ≤ Mmin ℓ / (α m * weightMass P_X P_cond w m)) := by
  have h1 := dualObj_le_lagrangian ℓ mode hPX P_cond w α νStar (isAnchorKernel_fullSet ℓ)
  rw [hνopt, kernelRisk_fullSet ℓ mode hPX hPcond] at h1
  have h2 : ∑ m : Fin M, νStar m * kernelShortfall ℓ P_X P_cond w α (fullSetKernel ℓ) m =
      -∑ m : Fin M, νStar m * α m * weightMass P_X P_cond w m := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [kernelShortfall_fullSet]
    ring
  rw [h2] at h1
  have hsum : ∑ m : Fin M, νStar m * α m * weightMass P_X P_cond w m ≤
      Mmin ℓ - optRand ℓ mode P_X P_cond w α := by linarith
  refine ⟨hsum, fun m hm => ?_⟩
  have hopt_nn : 0 ≤ optRand ℓ mode P_X P_cond w α := by
    obtain ⟨hne, _⟩ := optRand_nonempty_bddBelow ℓ hℓ mode hPX hPcond hw (fun j => le_of_lt (hα j))
    refine le_csInf hne ?_
    rintro v ⟨π, ⟨hπ, _⟩, rfl⟩
    exact kernelRisk_nonneg ℓ hℓ mode hPX hPcond hπ
  have hμ_nn : ∀ j : Fin M, 0 ≤ weightMass P_X P_cond w j := fun j =>
    Finset.sum_nonneg fun x _ => mul_nonneg (hPX.1 x)
      (Finset.sum_nonneg fun y _ => mul_nonneg (hw j x y) ((hPcond x).1 y))
  have hterm : νStar m * (α m * weightMass P_X P_cond w m) ≤
      ∑ j : Fin M, νStar j * α j * weightMass P_X P_cond w j := by
    have : νStar m * (α m * weightMass P_X P_cond w m) =
      νStar m * α m * weightMass P_X P_cond w m := by ring
    rw [this]
    exact Finset.single_le_sum
      (fun j _ => mul_nonneg (mul_nonneg (hν0 j) (le_of_lt (hα j))) (hμ_nn j))
      (Finset.mem_univ m)
  rw [le_div_iff₀ (mul_pos (hα m) hm)]
  linarith

open Classical in
/-- **Lemma 3(3): Exact 1-Line Mixture-Padding Sensitivity.**
For every `η ∈ [0, 1]`, tightening all targets to `α'_m = (1 - η) α_m` increases the
population risk optimum by at most `η (M_min - OPT_rand(α))`. -/
theorem mixture_padding_sensitivity {X Y A : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    [Fintype A] [Nonempty A] {M : ℕ}
    (ℓ : A → Y → ℝ) (hℓ : ∀ a y, 0 ≤ ℓ a y) (mode : RiskMode X)
    {P_X : X → ℝ} (hPX : IsProbDist P_X)
    {P_cond : X → Y → ℝ} (hPcond : ∀ x, IsProbDist (P_cond x))
    {w : Fin M → X → Y → ℝ} (hw : ∀ m x y, 0 ≤ w m x y)
    {α : Fin M → ℝ} (hα : ∀ m, 0 ≤ α m)
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    optRand ℓ mode P_X P_cond w (fun m => (1 - η) * α m) ≤
      optRand ℓ mode P_X P_cond w α + η * (Mmin ℓ - optRand ℓ mode P_X P_cond w α) := by
  let α' : Fin M → ℝ := fun m => (1 - η) * α m
  have hα'0 : ∀ m, 0 ≤ α' m := fun m => mul_nonneg (by linarith) (hα m)
  obtain ⟨hne, hbdd⟩ := optRand_nonempty_bddBelow ℓ hℓ mode hPX hPcond hw hα
  obtain ⟨_, hbdd'⟩ := optRand_nonempty_bddBelow ℓ hℓ mode hPX hPcond hw hα'0
  have hbound :
    ∀ v ∈ {v | ∃ π, IsFeasibleKernel ℓ P_X P_cond w α π ∧ kernelRisk ℓ mode P_X P_cond π = v},
      optRand ℓ mode P_X P_cond w α' ≤ (1 - η) * v + η * Mmin ℓ := by
    rintro _ ⟨π, ⟨hπ, hfeas⟩, rfl⟩
    let π_η : X → Anchor A Y → ℝ := fun x k => (1 - η) * π x k + η * fullSetKernel ℓ x k
    have hπ_η : IsAnchorKernel π_η := fun x => by
      refine ⟨fun k => by nlinarith [(hπ x).1 k, (isAnchorKernel_fullSet ℓ x).1 k], ?_⟩
      dsimp only [π_η]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        (hπ x).2, (isAnchorKernel_fullSet ℓ x).2]
      ring
    have hfeas_η : IsFeasibleKernel ℓ P_X P_cond w α' π_η := by
      refine ⟨hπ_η, fun m => ?_⟩
      rw [kernelShortfall_eq]
      have hcov : kernelCov ℓ P_X P_cond w π_η m =
          (1 - η) * kernelCov ℓ P_X P_cond w π m + η * weightMass P_X P_cond w m := by
        unfold kernelCov π_η fullSetKernel
        simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum,
          mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
        · rw [weightMass_eq_sum_covWeight, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [sum_dirac_mul, sublevelSet_anchorUniv]
          ring
      have hm := hfeas m
      rw [kernelShortfall_eq] at hm
      rw [hcov]
      dsimp only [α']
      nlinarith
    have hrisk : kernelRisk ℓ mode P_X P_cond π_η =
        (1 - η) * kernelRisk ℓ mode P_X P_cond π + η * Mmin ℓ := by
      unfold kernelRisk π_η
      simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum,
        mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
      · rw [← kernelRisk_fullSet ℓ mode hPX hPcond]
        unfold kernelRisk
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
    exact hrisk ▸ csInf_le hbdd' ⟨π_η, hfeas_η, rfl⟩
  by_cases hη_eq1 : η = 1
  · subst hη_eq1
    obtain ⟨v, hv⟩ := hne
    have h := hbound v hv
    linarith
  · have hpos : 0 < 1 - η := lt_of_le_of_ne (by
      linarith) (Ne.symm (sub_ne_zero.mpr (Ne.symm hη_eq1)))
    have hle : (optRand ℓ mode P_X P_cond w α' - η * Mmin ℓ) / (1 - η) ≤
        optRand ℓ mode P_X P_cond w α := by
      refine le_csInf hne fun v hv => ?_
      rw [div_le_iff₀ hpos]
      linarith [hbound v hv]
    have hmul := (div_le_iff₀ hpos).mp hle
    linarith

/-! ## Section 3: Weighted Exchangeability (Lemma 4) & Weighted `Mix-ROCP` Calibration Core (Lemma
5(1)–(3)) -/

/-- Product distribution of `n` i.i.d. draws from a finite probability distribution `q`. -/
def prodDist {Z : Type*} (n : ℕ) (q : Z → ℝ) : (Fin n → Z) → ℝ :=
  fun D => ∏ i : Fin n, q (D i)

lemma prodDist_nonneg {Z : Type*} [Fintype Z] {n : ℕ} {q : Z → ℝ}
    (hq : IsProbDist q) (D : Fin n → Z) : 0 ≤ prodDist n q D :=
  Finset.prod_nonneg fun i _ => hq.1 (D i)

lemma isProbDist_prodDist {Z : Type*} [Fintype Z] (n : ℕ) {q : Z → ℝ}
    (hq : IsProbDist q) : IsProbDist (prodDist n q) := by
  refine ⟨prodDist_nonneg hq, ?_⟩
  unfold prodDist
  have h := (Fintype.prod_sum (fun (_ : Fin n) (z : Z) => q z)).symm
  simpa [hq.2] using h

lemma prodDist_perm_inv {Z : Type*} {n : ℕ} (q : Z → ℝ)
    (σ : Equiv.Perm (Fin n)) (D : Fin n → Z) :
    prodDist n q (D ∘ σ) = prodDist n q D := by
  unfold prodDist
  exact Equiv.prod_comp σ (fun i => q (D i))

/-- An exchangeable (permutation-invariant) finite probability distribution on `n + 1` samples. -/
def IsExchangeable {Z : Type*} [Fintype Z] {n : ℕ} (μ : (Fin (n + 1) → Z) → ℝ) : Prop :=
  IsProbDist μ ∧ ∀ (σ : Equiv.Perm (Fin (n + 1))) (D : Fin (n + 1) → Z), μ (D ∘ σ) = μ D

lemma isExchangeable_prodDist {Z : Type*} [Fintype Z] (n : ℕ) {q : Z → ℝ}
    (hq : IsProbDist q) : IsExchangeable (prodDist (n + 1) q) :=
  ⟨isProbDist_prodDist (n + 1) hq, fun σ D => prodDist_perm_inv q σ D⟩

/-- **Lemma 4: Unconditional Weighted Exchangeability Orbit-Averaging.**
Requires ZERO division by random empirical counts, works for `n = 0`, arbitrary ties,
and arbitrary nonnegative weights. -/
theorem weighted_exchangeability_coverage {Z : Type*} [Fintype Z] {n : ℕ}
    {μ : (Fin (n + 1) → Z) → ℝ} (hμ : IsExchangeable μ)
    (wt : Z → ℝ) (α_m : ℝ)
    (F : Z → (Fin (n + 1) → Z) → ℝ)
    (hperm : ∀ (σ : Equiv.Perm (Fin (n + 1))) (D : Fin (n + 1) → Z) (i : Fin (n + 1)),
      F (D (σ i)) (D ∘ σ) = F (D (σ i)) D)
    (hdet : ∀ D : Fin (n + 1) → Z,
      (1 - α_m) * (∑ i : Fin (n + 1), wt (D i)) ≤ ∑ i : Fin (n + 1), wt (D i) * F (D i) D) :
    (1 - α_m) * (∑ D : Fin (n + 1) → Z, μ D * wt (D (Fin.last n))) ≤
      ∑ D : Fin (n + 1) → Z, μ D * (wt (D (Fin.last n)) * F (D (Fin.last n)) D) := by
  have hcoord_F : ∀ i : Fin (n + 1),
      ∑ D : Fin (n + 1) → Z, μ D * (wt (D (Fin.last n)) * F (D (Fin.last n)) D) =
        ∑ D : Fin (n + 1) → Z, μ D * (wt (D i) * F (D i) D) := by
    intro i
    let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap (Fin.last n) i
    let e : (Fin (n + 1) → Z) ≃ (Fin (n + 1) → Z) :=
      { toFun := fun D => D ∘ σ
        invFun := fun D => D ∘ σ.symm
        left_inv := fun D => by funext k; simp [Function.comp]
        right_inv := fun D => by funext k; simp [Function.comp] }
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun D _ => ?_
    change μ (D ∘ σ) * (wt ((D ∘ σ) (Fin.last n)) * F ((D ∘ σ) (Fin.last n)) (D ∘ σ)) =
      μ D * (wt (D i) * F (D i) D)
    rw [hμ.2 σ D]
    have hlast : (D ∘ σ) (Fin.last n) = D i := by simp [Function.comp, σ]
    have hF : F ((D ∘ σ) (Fin.last n)) (D ∘ σ) = F (D i) D := by
      have := hperm σ D (Fin.last n)
      simpa [Function.comp, σ] using this
    rw [hF, hlast]
  have hcoord_w : ∀ i : Fin (n + 1),
      ∑ D : Fin (n + 1) → Z, μ D * wt (D (Fin.last n)) =
        ∑ D : Fin (n + 1) → Z, μ D * wt (D i) := by
    intro i
    let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap (Fin.last n) i
    let e : (Fin (n + 1) → Z) ≃ (Fin (n + 1) → Z) :=
      { toFun := fun D => D ∘ σ
        invFun := fun D => D ∘ σ.symm
        left_inv := fun D => by funext k; simp [Function.comp]
        right_inv := fun D => by funext k; simp [Function.comp] }
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun D _ => ?_
    change μ (D ∘ σ) * wt ((D ∘ σ) (Fin.last n)) = μ D * wt (D i)
    rw [hμ.2 σ D]
    have hlast : (D ∘ σ) (Fin.last n) = D i := by simp [Function.comp, σ]
    rw [hlast]
  have hlhs : ((n : ℝ) + 1) * ((1 - α_m) * ∑ D : Fin (n + 1) → Z, μ D * wt (D (Fin.last n))) =
      ∑ D : Fin (n + 1) → Z, μ D * ((1 - α_m) * ∑ i : Fin (n + 1), wt (D i)) := by
    have hsum : ∑ i : Fin (n + 1), (∑ D : Fin (n + 1) → Z, μ D * wt (D i)) =
        ((n : ℝ) + 1) * ∑ D : Fin (n + 1) → Z, μ D * wt (D (Fin.last n)) := by
      simp_rw [← hcoord_w]
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    calc
      ((n : ℝ) + 1) * ((1 - α_m) * ∑ D : Fin (n + 1) → Z, μ D * wt (D (Fin.last n)))
        = (1 - α_m) * (((n : ℝ) + 1) * ∑ D : Fin (n + 1) → Z, μ D * wt (D (Fin.last n))) := by ring
      _ = (1 - α_m) * ∑ i : Fin (n + 1), ∑ D : Fin (n + 1) → Z, μ D * wt (D i) := by rw [← hsum]
      _ = (1 - α_m) * ∑ D : Fin (n + 1) → Z, ∑ i : Fin (n + 1), μ D * wt (D i) := by
        rw [Finset.sum_comm]
      _ = ∑ D : Fin (n + 1) → Z, μ D * ((1 - α_m) * ∑ i : Fin (n + 1), wt (D i)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun D _ => ?_
          rw [← Finset.mul_sum]
          ring
  have hrhs : ((n : ℝ) + 1) *
    (∑ D : Fin (n + 1) → Z, μ D * (wt (D (Fin.last n)) * F (D (Fin.last n)) D)) =
      ∑ D : Fin (n + 1) → Z, μ D * (∑ i : Fin (n + 1), wt (D i) * F (D i) D) := by
    have hsum : ∑ i : Fin (n + 1), ∑ D : Fin (n + 1) → Z, μ D * (wt (D i) * F (D i) D) =
        ((n : ℝ) + 1) * ∑ D : Fin (n + 1) →
          Z, μ D * (wt (D (Fin.last n)) * F (D (Fin.last n)) D) := by
      simp_rw [← hcoord_F]
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← hsum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [Finset.mul_sum]
  have hle : ((n : ℝ) + 1) * ((1 - α_m) * ∑ D : Fin (n + 1) → Z, μ D * wt (D (Fin.last n))) ≤
      ((n : ℝ) + 1) *
        (∑ D : Fin (n + 1) → Z, μ D * (wt (D (Fin.last n)) * F (D (Fin.last n)) D)) := by
    rw [hlhs, hrhs]
    exact Finset.sum_le_sum fun D _ => mul_le_mul_of_nonneg_left (hdet D) (hμ.1.1 D)
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  exact le_of_mul_le_mul_left hle hpos

/-- Conditional weighted coverage ratio corollary whenever `E[w(Z_{n+1})] > 0`. -/
lemma weighted_exchangeability_ratio {Z : Type*} [Fintype Z] {n : ℕ}
    {μ : (Fin (n + 1) → Z) → ℝ} (hμ : IsExchangeable μ)
    (wt : Z → ℝ) (α_m : ℝ)
    (F : Z → (Fin (n + 1) → Z) → ℝ)
    (hperm : ∀ (σ : Equiv.Perm (Fin (n + 1))) (D : Fin (n + 1) → Z) (i : Fin (n + 1)),
      F (D (σ i)) (D ∘ σ) = F (D (σ i)) D)
    (hdet : ∀ D : Fin (n + 1) → Z,
      (1 - α_m) * (∑ i : Fin (n + 1), wt (D i)) ≤ ∑ i : Fin (n + 1), wt (D i) * F (D i) D)
    (hpos : 0 < ∑ D : Fin (n + 1) → Z, μ D * wt (D (Fin.last n))) :
    1 - α_m ≤
      (∑ D : Fin (n + 1) → Z, μ D * (wt (D (Fin.last n)) * F (D (Fin.last n)) D)) /
        (∑ D : Fin (n + 1) → Z, μ D * wt (D (Fin.last n))) := by
  rw [le_div_iff₀ hpos]
  exact weighted_exchangeability_coverage hμ wt α_m F hperm hdet

/-! ### Weighted `Mix-ROCP` Calibration Core (Lemma 5(1)–(3)) -/

open Classical in
/-- Coupled bounded conformity score in `[0, 1]` for `Mix-ROCP`:
`0` if `y ∈ C_ora(x, u)`, and `valV v` if `y ∉ C_ora(x, u)`. -/
noncomputable def mixScore {X Y A U V : Type*} [Fintype Y]
    (ℓ : A → Y → ℝ) (κ : X → U → Anchor A Y) (valV : V → ℝ)
    (x : X) (u : U) (v : V) (y : Y) : ℝ :=
  if y ∈ sublevelSet ℓ (κ x u) then 0 else valV v

lemma mixScore_bounds {X Y A U V : Type*} [Fintype Y]
    (ℓ : A → Y → ℝ) (κ : X → U → Anchor A Y) {valV : V → ℝ}
    (hV : ∀ v, 0 ≤ valV v ∧ valV v ≤ 1) (x : X) (u : U) (v : V) (y : Y) :
    0 ≤ mixScore ℓ κ valV x u v y ∧ mixScore ℓ κ valV x u v y ≤ 1 := by
  unfold mixScore
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact hV v

/-- Exact finite-sample weighted quantile `q_hat_m(D) ∈ [0, 1]` on `n + 1` points. -/
noncomputable def weightedQuantile {n : ℕ} (wt ω : Fin (n + 1) → ℝ) (α_m : ℝ) : ℝ :=
  let Wtot := ∑ i : Fin (n + 1), wt i
  if Wtot = 0 ∨ α_m = 1 then 0
  else
    Finset.univ.inf' Finset.univ_nonempty fun j : Fin (n + 1) =>
      if (1 - α_m) * Wtot ≤ ∑ i : Fin (n + 1), wt i * (if ω i ≤ ω j then 1 else 0)
      then ω j else 1

lemma weightedQuantile_bounds {n : ℕ} {wt ω : Fin (n + 1) → ℝ} {α_m : ℝ}
    (hω : ∀ i, 0 ≤ ω i ∧ ω i ≤ 1) :
    0 ≤ weightedQuantile wt ω α_m ∧ weightedQuantile wt ω α_m ≤ 1 := by
  unfold weightedQuantile
  dsimp only
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · constructor
    · refine Finset.le_inf' Finset.univ_nonempty _ fun j _ => ?_
      split_ifs
      · exact (hω j).1
      · exact zero_le_one
    · refine le_trans (Finset.inf'_le _ (Finset.mem_univ (Fin.last n))) ?_
      split_ifs
      · exact (hω (Fin.last n)).2
      · exact le_rfl

lemma weightedQuantile_perm_inv {n : ℕ} (wt ω : Fin (n + 1) → ℝ) (α_m : ℝ)
    (σ : Equiv.Perm (Fin (n + 1))) :
    weightedQuantile (wt ∘ σ) (ω ∘ σ) α_m = weightedQuantile wt ω α_m := by
  unfold weightedQuantile
  have hW : ∑ i : Fin (n + 1), (wt ∘ σ) i = ∑ i : Fin (n + 1), wt i :=
    Equiv.sum_comp σ wt
  have hinner : ∀ j : Fin (n + 1),
      ∑ i : Fin (n + 1), (wt ∘ σ) i * (if (ω ∘ σ) i ≤ (ω ∘ σ) j then 1 else 0) =
        ∑ i : Fin (n + 1), wt i * (if ω i ≤ ω (σ j) then 1 else 0) := fun j =>
    Equiv.sum_comp σ (fun i => wt i * (if ω i ≤ ω (σ j) then 1 else 0))
  dsimp only
  rw [hW]
  split_ifs
  · rfl
  · simp_rw [hinner]
    apply le_antisymm
    · refine Finset.le_inf' Finset.univ_nonempty _ fun k _ => ?_
      have hle := Finset.inf'_le
        (fun j : Fin (n + 1) =>
          if (1 - α_m) * ∑ i, wt i ≤ ∑ i, wt i * (if ω i ≤ ω (σ j) then 1 else 0)
          then (ω ∘ σ) j else 1)
        (Finset.mem_univ (σ.symm k))
      simpa only [Function.comp_def, Equiv.apply_symm_apply] using hle
    · refine Finset.le_inf' Finset.univ_nonempty _ fun j _ => ?_
      have hle := Finset.inf'_le
        (fun k : Fin (n + 1) =>
          if (1 - α_m) * ∑ i, wt i ≤ ∑ i, wt i * (if ω i ≤ ω k then 1 else 0)
          then ω k else 1)
        (Finset.mem_univ (σ j))
      simpa only [Function.comp_def] using hle

/-- Non-dependent `Fin.snoc` helper for appending a test point to a calibration sample. -/
def snocTuple {Z : Type*} {n : ℕ} (D : Fin n → Z) (z : Z) : Fin (n + 1) → Z :=
  Fin.snoc (α := fun _ => Z) D z

@[simp] lemma snocTuple_last {Z : Type*} {n : ℕ} (D : Fin n → Z) (z : Z) :
    snocTuple D z (Fin.last n) = z := by
  simp [snocTuple]

@[simp] lemma snocTuple_castSucc {Z : Type*} {n : ℕ} (D : Fin n → Z) (z : Z) (i : Fin n) :
    snocTuple D z i.castSucc = D i := by
  simp [snocTuple]

@[simp] lemma snocTuple_init_self {Z : Type*} {n : ℕ} (D : Fin (n + 1) → Z) :
    snocTuple (Fin.init D) (D (Fin.last n)) = D := by
  exact Fin.snoc_init_self D

lemma weightedQuantile_det_cov {n : ℕ} {wt ω : Fin (n + 1) → ℝ} {α_m : ℝ}
    (hwt : ∀ i, 0 ≤ wt i) (hω : ∀ i, 0 ≤ ω i ∧ ω i ≤ 1)
    (hα0 : 0 ≤ α_m) :
    (1 - α_m) * (∑ i : Fin (n + 1), wt i) ≤
      ∑ i : Fin (n + 1), wt i * (if ω i ≤ weightedQuantile wt ω α_m then 1 else 0) := by
  unfold weightedQuantile
  set Wtot := ∑ i : Fin (n + 1), wt i
  have hWtot0 : 0 ≤ Wtot := Finset.sum_nonneg fun i _ => hwt i
  by_cases hguard : Wtot = 0 ∨ α_m = 1
  · rw [ite_eq_left hguard]
    rcases hguard with hW0 | hαeq1
    · rw [hW0, mul_zero]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (hwt i) (by split_ifs <;> linarith)
    · rw [hαeq1, sub_self, zero_mul]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (hwt i) (by split_ifs <;> linarith)
  · rw [ite_eq_right hguard]
    set f : Fin (n + 1) → ℝ := fun j =>
      if (1 - α_m) * Wtot ≤ ∑ i : Fin (n + 1), wt i * (if ω i ≤ ω j then 1 else 0)
      then ω j else 1
    obtain ⟨jStar, _, hjStar⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
    rw [hjStar]
    by_cases hcond : (1 - α_m) * Wtot ≤ ∑ i : Fin (n + 1), wt i * (if ω i ≤ ω jStar then 1 else 0)
    · simpa only [f, ite_eq_left hcond] using hcond
    · have hf1 : f jStar = 1 := ite_eq_right hcond
      rw [hf1]
      have hall : ∀ i : Fin (n + 1), wt i * (if ω i ≤ 1 then 1 else 0) = wt i := fun i => by
        rw [ite_eq_left (hω i).2, mul_one]
      simp_rw [hall]
      nlinarith

/-- Unified weighted `Mix-ROCP` threshold `η_hat(D) = max_{m ∈ [M]} q_hat_m(D)`. -/
noncomputable def mixEta {n M : ℕ} (wt : Fin M → Fin (n + 1) → ℝ)
    (ω : Fin (n + 1) → ℝ) (α : Fin M → ℝ) : ℝ :=
  if hM : (Finset.univ : Finset (Fin M)).Nonempty then
    Finset.univ.sup' hM fun m : Fin M => weightedQuantile (wt m) ω (α m)
  else 0

lemma mixEta_bounds {n M : ℕ} {wt : Fin M → Fin (n + 1) → ℝ} {ω : Fin (n + 1) → ℝ}
    {α : Fin M → ℝ} (hω : ∀ i, 0 ≤ ω i ∧ ω i ≤ 1) :
    0 ≤ mixEta wt ω α ∧ mixEta wt ω α ≤ 1 := by
  unfold mixEta
  by_cases hM : (Finset.univ : Finset (Fin M)).Nonempty
  · rw [dite_eq_left hM]
    have ⟨m₀, hm₀⟩ := hM
    constructor
    · exact le_trans (weightedQuantile_bounds (wt := wt m₀) (α_m := α m₀) hω).1
        (Finset.le_sup' (fun m => weightedQuantile (wt m) ω (α m)) hm₀)
    · exact Finset.sup'_le hM _ fun m _ => (weightedQuantile_bounds hω).2
  · rw [dite_eq_right hM]
    exact ⟨le_rfl, zero_le_one⟩

lemma mixEta_perm_inv {n M : ℕ} (wt : Fin M → Fin (n + 1) → ℝ)
    (ω : Fin (n + 1) → ℝ) (α : Fin M → ℝ) (σ : Equiv.Perm (Fin (n + 1))) :
    mixEta (fun m => wt m ∘ σ) (ω ∘ σ) α = mixEta wt ω α := by
  unfold mixEta
  by_cases hM : (Finset.univ : Finset (Fin M)).Nonempty
  · rw [dite_eq_left hM, dite_eq_left hM]
    refine Finset.sup'_congr hM rfl fun m _ => weightedQuantile_perm_inv (wt m) ω (α m) σ
  · rw [dite_eq_right hM, dite_eq_right hM]


end SolveAll.GroupLabelConditionalROCP

end

end Papers.group_rocp
