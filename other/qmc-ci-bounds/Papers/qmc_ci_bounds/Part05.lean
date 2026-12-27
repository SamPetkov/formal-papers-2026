module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Impossibility of Finite-Sample Valid Randomized Quasi-Monte Carlo Confidence
Intervals from Replicate Means Without Integrand Bounds",
Hexagon 2612.01053v1 (30 November 2026), https://hexagonmath.org/2612.01053v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/qmc-ci-bounds-lean/tree/035607762c6c9f3eec9af3a4f07bebdf4cd79d29
-/

public import Papers.qmc_ci_bounds.Part04

/-!
# Impossibility of Finite-Sample Valid Randomized Quasi-Monte Carlo Confidence Intervals from
Replicate Means Without Integrand Bounds (Part 5)

Part 5 of 9 of the Lean 4 formalization of Hexagon `2612.01053v1`.
-/

namespace Papers.qmc_ci_bounds

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology Matrix
open Filter Set Function
namespace SolveAll.QMCConfidenceIntervalsNoEnvelope

/-- Strict entire real-analytic smooth class on `[0, 1]^s` with uniformly bounded mixed partials
    and strict positive lower bound `1/2` on mixed partials of all orders (strictly inside Pan
    2026's
    factorial analytic smoothness class and non-convex Walsh/ANOVA cones). -/
def PanSmoothClass (s : ℕ) (f : (Fin s → ℝ) → ℝ) : Prop :=
  AnalyticOnNhd ℝ f Set.univ ∧
  (∃ K : ℝ, 0 ≤ K ∧ ∀ κ : Fin s → ℕ, ∀ x ∈ unitCube s, |mixedPartialDeriv κ f x| ≤ K) ∧
  (∀ κ : Fin s → ℕ, ∀ x ∈ unitCube s, (1 / 2 : ℝ) ≤ mixedPartialDeriv κ f x)

/-- Every function in `PanSmoothClass s` is `C^∞` (in fact `C^ω`) on `ℝ^s`. -/
lemma PanSmoothClass.contDiff {s : ℕ} {f : (Fin s → ℝ) → ℝ} (hf : PanSmoothClass s f)
    (n : WithTop ℕ∞) : ContDiff ℝ n f :=
  contDiffOn_univ.mp fun x _ => ((hf.1 x (Set.mem_univ x)).analyticWithinAt).contDiffWithinAt

lemma PanSmoothClass.continuous {s : ℕ} {f : (Fin s → ℝ) → ℝ} (hf : PanSmoothClass s f) :
    Continuous f :=
  continuousOn_univ.mp hf.1.continuousOn

lemma PanSmoothClass.measurable {s : ℕ} {f : (Fin s → ℝ) → ℝ} (hf : PanSmoothClass s f) :
    Measurable f :=
  measurable_pi_of_continuous hf.continuous

/-- `partialDeriv b` preserves `AnalyticOnNhd ℝ _ Set.univ`. -/
lemma analyticOnNhd_partialDeriv {s : ℕ} (b : Fin s) {f : (Fin s → ℝ) → ℝ}
    (hf : AnalyticOnNhd ℝ f Set.univ) :
    AnalyticOnNhd ℝ (partialDeriv b f) Set.univ :=
  (ContinuousLinearMap.apply ℝ ℝ (Pi.single b (1 : ℝ) : Fin s → ℝ)).comp_analyticOnNhd hf.fderiv

lemma analyticOnNhd_iterate_partialDeriv {s : ℕ} (b : Fin s) (m : ℕ) {f : (Fin s → ℝ) → ℝ}
    (hf : AnalyticOnNhd ℝ f Set.univ) :
    AnalyticOnNhd ℝ ((partialDeriv b)^[m] f) Set.univ := by
  induction m with
  | zero => exact hf
  | succ m ih =>
    rw [Function.iterate_succ']
    exact analyticOnNhd_partialDeriv b ih

lemma analyticOnNhd_foldr_partialDeriv {s : ℕ} (L : List (Fin s)) (κ : Fin s → ℕ)
    {f : (Fin s → ℝ) → ℝ} (hf : AnalyticOnNhd ℝ f Set.univ) :
    AnalyticOnNhd ℝ (L.foldr (fun b g => (partialDeriv b)^[κ b] g) f) Set.univ := by
  induction L with
  | nil => exact hf
  | cons a t ih => exact analyticOnNhd_iterate_partialDeriv a (κ a) ih

lemma partialDeriv_zero {s : ℕ} (b : Fin s) :
    partialDeriv b (fun _ : Fin s → ℝ => (0 : ℝ)) = fun _ => 0 := by
  ext x; simp [partialDeriv]

lemma iterate_partialDeriv_zero {s : ℕ} (b : Fin s) (m : ℕ) :
    (partialDeriv b)^[m] (fun _ : Fin s → ℝ => (0 : ℝ)) = fun _ => 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ', Function.comp_apply, ih, partialDeriv_zero]

lemma foldr_partialDeriv_zero {s : ℕ} (L : List (Fin s)) (κ : Fin s → ℕ) :
    L.foldr (fun b g => (partialDeriv b)^[κ b] g) (fun _ : Fin s → ℝ => (0 : ℝ)) = fun _ => 0 := by
  induction L with
  | nil => rfl
  | cons a t ih => simp only [List.foldr_cons, ih, iterate_partialDeriv_zero]

lemma partialDeriv_add {s : ℕ} (b : Fin s) {f g : (Fin s → ℝ) → ℝ}
    (hf : AnalyticOnNhd ℝ f Set.univ) (hg : AnalyticOnNhd ℝ g Set.univ) :
    partialDeriv b (fun x => f x + g x) = fun x => partialDeriv b f x + partialDeriv b g x := by
  ext x
  unfold partialDeriv
  rw [fderiv_fun_add (hf x (Set.mem_univ x)).differentiableAt
    (hg x (Set.mem_univ x)).differentiableAt]
  rfl

lemma iterate_partialDeriv_add {s : ℕ} (b : Fin s) (m : ℕ) {f g : (Fin s → ℝ) → ℝ}
    (hf : AnalyticOnNhd ℝ f Set.univ) (hg : AnalyticOnNhd ℝ g Set.univ) :
    (partialDeriv b)^[m] (fun x => f x + g x) =
      fun x => (partialDeriv b)^[m] f x + (partialDeriv b)^[m] g x := by
  induction m generalizing f g with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      partialDeriv_add b hf hg]
    exact ih (analyticOnNhd_partialDeriv b hf) (analyticOnNhd_partialDeriv b hg)

lemma mixedPartialDeriv_add {s : ℕ} (κ : Fin s → ℕ) {f g : (Fin s → ℝ) → ℝ}
    (hf : AnalyticOnNhd ℝ f Set.univ) (hg : AnalyticOnNhd ℝ g Set.univ) :
    mixedPartialDeriv κ (fun x => f x + g x) =
      fun x => mixedPartialDeriv κ f x + mixedPartialDeriv κ g x := by
  unfold mixedPartialDeriv
  suffices ∀ L : List (Fin s),
      L.foldr (fun b h => (partialDeriv b)^[κ b] h) (fun x => f x + g x) =
      fun x => L.foldr (fun b h => (partialDeriv b)^[κ b] h) f x +
               L.foldr (fun b h => (partialDeriv b)^[κ b] h) g x from this _
  intro L
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldr_cons, ih]
    exact iterate_partialDeriv_add a (κ a)
      (analyticOnNhd_foldr_partialDeriv t κ hf)
      (analyticOnNhd_foldr_partialDeriv t κ hg)

/-- Coordinate composition `x ↦ h (x b₀)` is entire analytic when `h : ℝ → ℝ` is. -/
lemma analyticOnNhd_comp_proj {s : ℕ} (b₀ : Fin s) {h : ℝ → ℝ}
    (hh : AnalyticOnNhd ℝ h Set.univ) :
    AnalyticOnNhd ℝ (fun x : Fin s → ℝ => h (x b₀)) Set.univ := by
  intro x _
  have hp : AnalyticAt ℝ (fun y : Fin s → ℝ => y b₀) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s => ℝ) b₀).analyticAt x
  exact AnalyticAt.comp_of_eq (hh (x b₀) (Set.mem_univ _)) hp rfl

lemma partialDeriv_comp_proj {s : ℕ} (b b₀ : Fin s) {h : ℝ → ℝ}
    (hh : AnalyticOnNhd ℝ h Set.univ) :
    partialDeriv b (fun x : Fin s → ℝ => h (x b₀)) =
      if b = b₀ then (fun x => deriv h (x b₀)) else (fun _ => 0) := by
  ext x
  have hproj : HasFDerivAt (fun y : Fin s → ℝ => y b₀)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s => ℝ) b₀) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s => ℝ) b₀).hasFDerivAt
  have hhd : HasDerivAt h (deriv h (x b₀)) (x b₀) :=
    (hh (x b₀) (Set.mem_univ _)).differentiableAt.hasDerivAt
  have hcomp := hhd.comp_hasFDerivAt x hproj
  change fderiv ℝ (h ∘ fun y : Fin s → ℝ => y b₀) x (Pi.single b 1) = _
  rw [hcomp.fderiv]
  change deriv h (x b₀) * Pi.single (M := fun _ : Fin s => ℝ) b (1 : ℝ) b₀ = _
  by_cases hbb : b = b₀
  · subst hbb; simp
  · rw [ite_eq_right hbb, Pi.single_eq_of_ne (Ne.symm hbb), mul_zero]

lemma iterate_partialDeriv_comp_proj {s : ℕ} (b b₀ : Fin s) (m : ℕ) {h : ℝ → ℝ}
    (hh : AnalyticOnNhd ℝ h Set.univ) :
    (partialDeriv b)^[m] (fun x : Fin s → ℝ => h (x b₀)) =
      if b = b₀ then (fun x => (deriv^[m] h) (x b₀))
      else if m = 0 then (fun x => h (x b₀)) else (fun _ => 0) := by
  by_cases hbb : b = b₀
  · subst hbb
    rw [ite_eq_left rfl]
    induction m generalizing h with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        partialDeriv_comp_proj b b hh, ite_eq_left rfl]
      exact ih hh.deriv
  · rw [ite_eq_right hbb]
    cases m with
    | zero => simp
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      rw [Function.iterate_succ_apply, partialDeriv_comp_proj b b₀ hh, ite_eq_right hbb,
        iterate_partialDeriv_zero]

lemma mixedPartialDeriv_comp_proj {s : ℕ} (b₀ : Fin s) (κ : Fin s → ℕ) {h : ℝ → ℝ}
    (hh : AnalyticOnNhd ℝ h Set.univ) :
    mixedPartialDeriv κ (fun x : Fin s → ℝ => h (x b₀)) =
      if (∀ b : Fin s, b ≠ b₀ → κ b = 0) then (fun x => (deriv^[κ b₀] h) (x b₀))
      else (fun _ => 0) := by
  unfold mixedPartialDeriv
  suffices ∀ (L : List (Fin s)), L.Nodup →
      L.foldr (fun b g => (partialDeriv b)^[κ b] g) (fun x : Fin s → ℝ => h (x b₀)) =
        if (∀ b ∈ L, b ≠ b₀ → κ b = 0) then
          (if b₀ ∈ L then (fun x => (deriv^[κ b₀] h) (x b₀)) else (fun x => h (x b₀)))
        else (fun _ => 0) by
    have hnd := List.nodup_finRange s
    have hmem : b₀ ∈ List.finRange s := List.mem_finRange b₀
    have hres := this (List.finRange s) hnd
    rw [hres]
    have hiff : (∀ b ∈ List.finRange s, b ≠ b₀ → κ b = 0) ↔ (∀ b : Fin s, b ≠ b₀ → κ b = 0) := by
      simp [List.mem_finRange]
    by_cases hc : ∀ b : Fin s, b ≠ b₀ → κ b = 0
    · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hmem, ite_eq_left hc]
    · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc]
  intro L hnd
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.foldr_cons, ih hnd.2]
    by_cases ht : ∀ b ∈ t, b ≠ b₀ → κ b = 0
    · rw [ite_eq_left ht]
      by_cases ha : a = b₀
      · subst ha
        have hnot : a ∉ t := hnd.1
        rw [ite_eq_right hnot]
        have hall : ∀ b ∈ a :: t, b ≠ a → κ b = 0 := by
          intro b hb hne
          rcases List.mem_cons.mp hb with rfl | hbt
          · exact (hne rfl).elim
          · exact ht b hbt hne
        rw [ite_eq_left hall, ite_eq_left (List.mem_cons_self),
          iterate_partialDeriv_comp_proj a a (κ a) hh, ite_eq_left rfl]
      · by_cases hka : κ a = 0
        · have hall : ∀ b ∈ a :: t, b ≠ b₀ → κ b = 0 := by
            intro b hb hne
            rcases List.mem_cons.mp hb with rfl | hbt
            · exact hka
            · exact ht b hbt hne
          rw [ite_eq_left hall, hka]
          have hmem_iff : b₀ ∈ a :: t ↔ b₀ ∈ t := by
            simp [List.mem_cons, Ne.symm ha]
          simp [hmem_iff]
        · have hnotall : ¬ (∀ b ∈ a :: t, b ≠ b₀ → κ b = 0) :=
            fun hall => hka (hall a List.mem_cons_self ha)
          rw [ite_eq_right hnotall]
          split_ifs with hbt
          · rw [iterate_partialDeriv_comp_proj a b₀ (κ a) (hh.iterated_deriv (κ b₀)),
              ite_eq_right ha, ite_eq_right hka]
          · rw [iterate_partialDeriv_comp_proj a b₀ (κ a) hh, ite_eq_right ha, ite_eq_right hka]
    · rw [ite_eq_right ht]
      have hnotall : ¬ (∀ b ∈ a :: t, b ≠ b₀ → κ b = 0) :=
        fun hall => ht fun b hb => hall b (List.mem_cons_of_mem a hb)
      rw [ite_eq_right hnotall, iterate_partialDeriv_zero]

/-- Product `∏ b ∈ S, expReal (x b)` is entire analytic and invariant under `partialDeriv b` (`b ∈
S`). -/
lemma expProd_finset_props {s : ℕ} (S : Finset (Fin s)) :
    AnalyticOnNhd ℝ (fun x : Fin s → ℝ => ∏ j ∈ S, expReal (x j)) Set.univ ∧
    ∀ b : Fin s, partialDeriv b (fun x : Fin s → ℝ => ∏ j ∈ S, expReal (x j)) =
      if b ∈ S then (fun x => ∏ j ∈ S, expReal (x j)) else (fun _ => 0) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using analyticOnNhd_const (𝕜 := ℝ) (v := (1 : ℝ)) (s := Set.univ), fun b => ?_⟩
    ext x; simp [partialDeriv]
  | insert a S ha ih =>
    have hfun : (fun x : Fin s → ℝ => ∏ j ∈ insert a S, expReal (x j)) =
        fun x => expReal (x a) * ∏ j ∈ S, expReal (x j) := by
      ext x; exact Finset.prod_insert ha
    rw [hfun]
    have ha_an : AnalyticOnNhd ℝ (fun x : Fin s → ℝ => expReal (x a)) Set.univ :=
      analyticOnNhd_comp_proj a analyticOnNhd_expReal
    refine ⟨ha_an.mul ih.1, fun b => ?_⟩
    ext x
    have hd1 : DifferentiableAt ℝ (fun y : Fin s → ℝ => expReal (y a)) x :=
      (ha_an x (Set.mem_univ x)).differentiableAt
    have hd2 : DifferentiableAt ℝ (fun y : Fin s → ℝ => ∏ j ∈ S, expReal (y j)) x :=
      (ih.1 x (Set.mem_univ x)).differentiableAt
    have hmul : partialDeriv b (fun y => expReal (y a) * ∏ j ∈ S, expReal (y j)) x =
        expReal (x a) * partialDeriv b (fun y => ∏ j ∈ S, expReal (y j)) x +
        partialDeriv b (fun y => expReal (y a)) x * ∏ j ∈ S, expReal (x j) := by
      unfold partialDeriv
      rw [fderiv_fun_mul hd1 hd2]
      change expReal (x a) * fderiv ℝ (fun y => ∏ j ∈ S, expReal (y j)) x (Pi.single b 1) +
        (∏ j ∈ S, expReal (x j)) * fderiv ℝ (fun y => expReal (y a)) x (Pi.single b 1) = _
      ring
    rw [hmul, ih.2 b, partialDeriv_comp_proj b a analyticOnNhd_expReal, deriv_expReal]
    by_cases hba : b = a
    · subst hba; simp [ha]
    · by_cases hbS : b ∈ S
      · simp [hba, hbS]
      · simp [hba, hbS]

lemma analyticOnNhd_expProd (s : ℕ) :
    AnalyticOnNhd ℝ (fun x : Fin s → ℝ => ∏ b : Fin s, expReal (x b)) Set.univ :=
  (expProd_finset_props (Finset.univ : Finset (Fin s))).1

lemma partialDeriv_expProd {s : ℕ} (b : Fin s) :
    partialDeriv b (fun x : Fin s → ℝ => ∏ j : Fin s, expReal (x j)) =
      fun x => ∏ j : Fin s, expReal (x j) := by
  simpa using (expProd_finset_props (Finset.univ : Finset (Fin s))).2 b

lemma mixedPartialDeriv_expProd {s : ℕ} (κ : Fin s → ℕ) :
    mixedPartialDeriv κ (fun x : Fin s → ℝ => ∏ j : Fin s, expReal (x j)) =
      fun x => ∏ j : Fin s, expReal (x j) := by
  unfold mixedPartialDeriv
  suffices ∀ L : List (Fin s),
      L.foldr (fun b g => (partialDeriv b)^[κ b] g) (fun x : Fin s → ℝ =>
        ∏ j : Fin s, expReal (x j)) =
      fun x => ∏ j : Fin s, expReal (x j) from this _
  intro L
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldr_cons, ih]
    have hit : ∀ m : ℕ, (partialDeriv a)^[m] (fun x : Fin s → ℝ => ∏ j : Fin s, expReal (x j)) =
        fun x => ∏ j : Fin s, expReal (x j) := by
      intro m
      induction m with
      | zero => rfl
      | succ m ihm => rw [Function.iterate_succ', Function.comp_apply, ihm, partialDeriv_expProd]
    exact hit (κ a)

/-- `m`-th derivative of a 1D monomial `t ↦ c * t ^ N`. -/
lemma iterate_deriv_const_mul_pow (m N : ℕ) (c : ℝ) :
    deriv^[m] (fun t : ℝ => c * t ^ N) =
      if m ≤ N then (fun t => c * ((N.descFactorial m : ℕ) : ℝ) * t ^ (N - m))
      else (fun _ => 0) := by
  induction m generalizing N c with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    cases N with
    | zero =>
      have h0' : deriv (fun t : ℝ => c * t ^ 0) = fun _ => 0 := by
        ext t; simp [deriv_const]
      rw [h0']
      have hiter0 : deriv^[m] (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := by
        clear ih
        induction m with
        | zero => rfl
        | succ k ihk =>
          rw [Function.iterate_succ', Function.comp_apply, ihk]; ext t; exact deriv_const t 0
      rw [hiter0, ite_eq_right (by omega)]
    | succ N =>
      have hd : deriv (fun t : ℝ => c * t ^ (N + 1)) = fun t => (c * ((N + 1 : ℕ) : ℝ)) * t ^ N :=
        by
        ext t
        have hp : HasDerivAt (fun u : ℝ => u ^ (N + 1)) (((N + 1 : ℕ) : ℝ) * t ^ N) t :=
          hasDerivAt_pow (N + 1) t
        have hcm : HasDerivAt (fun u : ℝ => c * u ^ (N + 1)) (c * (((N + 1 : ℕ) : ℝ) * t ^ N)) t :=
          by simpa [Pi.mul_def] using ((hasFDerivAt_const c t).smul hp.hasFDerivAt).hasDerivAt
        rw [hcm.deriv]; ring
      rw [hd, ih N (c * ((N + 1 : ℕ) : ℝ))]
      by_cases hle : m ≤ N
      · rw [ite_eq_left hle, ite_eq_left (by omega : m + 1 ≤ N + 1)]
        ext t
        have hdesc : (N + 1).descFactorial (m + 1) = (N + 1) * N.descFactorial m :=
          Nat.succ_descFactorial_succ N m
        rw [hdesc, Nat.cast_mul, show N + 1 - (m + 1) = N - m by omega]
        ring
      · rw [ite_eq_right hle, ite_eq_right (by omega : ¬ m + 1 ≤ N + 1)]

lemma analyticOnNhd_const_mul_pow (c : ℝ) (N : ℕ) :
    AnalyticOnNhd ℝ (fun t : ℝ => c * t ^ N) Set.univ := by
  exact (analyticOnNhd_const (v := c)).mul (analyticOnNhd_id.pow N)

/-- Exponential-series coefficient vector encoding the zero-mean perturbation `g_θ(t)`. -/
noncomputable def perturbCoeff (θ : ℕ → ℝ) : ℕ → ℝ
  | 0 => - ∑' k : ℕ, (θ k / ((k + 1).factorial : ℝ)) * (1 / ((k + 2 : ℕ) : ℝ))
  | k + 1 => θ k

/-- Zero-mean analytic perturbation function `g_θ(t)`. -/
noncomputable def perturbFn (θ : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑' k : ℕ, (θ k / ((k + 1).factorial : ℝ)) * (t ^ (k + 1) - 1 / ((k + 2 : ℕ) : ℝ))

lemma abs_perturbCoeff_le {θ : ℕ → ℝ} (hθ : ∀ k, |θ k| ≤ 1 / 2) :
    ∀ j : ℕ, |perturbCoeff θ j| ≤ 1 / 2 := by
  intro j
  cases j with
  | succ k => exact hθ k
  | zero =>
    unfold perturbCoeff
    rw [abs_neg]
    have hs_exp :
      Summable (fun k : ℕ => (1 / 2 : ℝ) * ((1 / ((k + 2).factorial : ℝ)) * (1 : ℝ) ^ (k + 2))) :=
      ((summable_expReal 1).comp_injective (add_left_injective 2)).mul_left (1 / 2 : ℝ)
    have hle_term : ∀ k : ℕ,
        ‖(θ k / ((k + 1).factorial : ℝ)) * (1 / ((k + 2 : ℕ) : ℝ))‖ ≤
          (1 / 2 : ℝ) * ((1 / ((k + 2).factorial : ℝ)) * (1 : ℝ) ^ (k + 2)) := by
      intro k
      rw [Real.norm_eq_abs, abs_mul, abs_div, Nat.abs_cast,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((k + 2 : ℕ) : ℝ))]
      have hfac : ((k + 2).factorial : ℝ) = ((k + 2 : ℕ) : ℝ) * ((k + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      rw [hfac, one_pow, mul_one]
      have heq : |θ k| / ((k + 1).factorial : ℝ) * (1 / ((k + 2 : ℕ) : ℝ)) =
          |θ k| * (1 / (((k + 2 : ℕ) : ℝ) * ((k + 1).factorial : ℝ))) := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right (hθ k) (by positivity)
    have hs_norm :
      Summable (fun k : ℕ => ‖(θ k / ((k + 1).factorial : ℝ)) * (1 / ((k + 2 : ℕ) : ℝ))‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle_term hs_exp
    have htail_sum : ∑' k : ℕ, (1 / ((k + 2).factorial : ℝ)) * (1 : ℝ) ^ (k + 2) = expReal 1 - 2 :=
      by
      have hs0 := summable_expReal 1
      have hs1 : Summable (fun k : ℕ => (1 / ((k + 1).factorial : ℝ)) * (1 : ℝ) ^ (k + 1)) :=
        hs0.comp_injective (add_left_injective 1)
      have h1 : expReal 1 = 1 + 1 + ∑' k : ℕ, (1 / ((k + 2).factorial : ℝ)) * (1 : ℝ) ^ (k + 2) :=
        by
        unfold expReal expSeries
        rw [hs0.tsum_eq_zero_add, hs1.tsum_eq_zero_add]; simp [add_assoc]
      linarith
    rw [← Real.norm_eq_abs]
    calc ‖∑' k : ℕ, (θ k / ((k + 1).factorial : ℝ)) * (1 / ((k + 2 : ℕ) : ℝ))‖
        ≤ ∑' k : ℕ, ‖(θ k / ((k + 1).factorial : ℝ)) * (1 / ((k + 2 : ℕ) : ℝ))‖ :=
          norm_tsum_le_tsum_norm hs_norm
      _ ≤ ∑' k : ℕ, (1 / 2 : ℝ) * ((1 / ((k + 2).factorial : ℝ)) * (1 : ℝ) ^ (k + 2)) :=
          hs_norm.tsum_le_tsum hle_term hs_exp
      _ = (1 / 2 : ℝ) * (expReal 1 - 2) := by rw [tsum_mul_left, htail_sum]
      _ ≤ 1 / 2 := by linarith [expReal_one_lt_three]

lemma perturbFn_eq_expSeries {θ : ℕ → ℝ} (hθ : ∀ k, |θ k| ≤ 1 / 2) :
    perturbFn θ = expSeries (perturbCoeff θ) := by
  ext t
  unfold perturbFn expSeries
  have hs := summable_expSeries (by norm_num : (0 : ℝ) ≤ 1 / 2) (abs_perturbCoeff_le hθ) t
  rw [hs.tsum_eq_zero_add]
  simp only [Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one, perturbCoeff]
  have hs1 : Summable (fun k : ℕ => (θ k / ((k + 1).factorial : ℝ)) * t ^ (k + 1)) := by
    simpa only [Function.comp_def, perturbCoeff] using hs.comp_injective Nat.succ_injective
  have hs2 : Summable (fun k : ℕ => (θ k / ((k + 1).factorial : ℝ)) * (1 / ((k + 2 : ℕ) : ℝ))) := by
    have hs_e : Summable (fun k : ℕ => (1 / ((k + 1).factorial : ℝ)) * (1 : ℝ) ^ (k + 1)) := by
      simpa only [Function.comp_def] using (summable_expReal 1).comp_injective Nat.succ_injective
    refine Summable.of_norm_bounded (g :=
      fun k => (1 / 2 : ℝ) * ((1 / ((k + 1).factorial : ℝ)) * (1 : ℝ) ^ (k + 1)))
      (hs_e.mul_left (1 / 2 : ℝ)) fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_div, Nat.abs_cast,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((k + 2 : ℕ) : ℝ)), one_pow, mul_one]
    have hle1 : (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ k + 2)
    calc |θ k| / ((k + 1).factorial : ℝ) * (1 / ((k + 2 : ℕ) : ℝ))
        ≤ ((1 / 2 : ℝ) / ((k + 1).factorial : ℝ)) * 1 := by
          exact mul_le_mul (div_le_div_of_nonneg_right (hθ k) (Nat.cast_nonneg _))
            hle1 (by positivity) (by positivity)
      _ = (1 / 2 : ℝ) * (1 / ((k + 1).factorial : ℝ)) := by ring
  rw [add_comm, ← sub_eq_add_neg, ← hs1.tsum_sub hs2]
  refine tsum_congr fun k => by ring

/-- Witness family `f_{N, θ}` for the unconditional impossibility proof. -/
noncomputable def witnessFn (s : ℕ) (hs : 1 ≤ s) (Δ : ℝ) (N : ℕ) (θ : ℕ → ℝ)
    (x : Fin s → ℝ) : ℝ :=
  (∏ b : Fin s, expReal (x b)) +
  Δ * ((N + 1 : ℕ) : ℝ) * (x ⟨0, hs⟩) ^ N +
  perturbFn θ (x ⟨0, hs⟩)

/-- Every witness `witnessFn s hs Δ N θ` (`Δ ≥ 0`, `|θ_k| ≤ 1/2`) lies in `PanSmoothClass s`. -/
lemma witnessFn_mem_PanSmoothClass (s : ℕ) (hs : 1 ≤ s) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (N : ℕ) {θ : ℕ → ℝ} (hθ : ∀ k, |θ k| ≤ 1 / 2) :
    PanSmoothClass s (witnessFn s hs Δ N θ) := by
  let b₀ : Fin s := ⟨0, hs⟩
  have hP_an : AnalyticOnNhd ℝ (fun x : Fin s → ℝ => ∏ b : Fin s, expReal (x b)) Set.univ :=
    analyticOnNhd_expProd s
  have hS_an : AnalyticOnNhd ℝ (fun x : Fin s → ℝ => Δ * ((N + 1 : ℕ) : ℝ) * (x b₀) ^ N) Set.univ :=
    analyticOnNhd_comp_proj b₀ (analyticOnNhd_const_mul_pow (Δ * ((N + 1 : ℕ) : ℝ)) N)
  have hG1_an : AnalyticOnNhd ℝ (perturbFn θ) Set.univ := by
    rw [perturbFn_eq_expSeries hθ]
    exact analyticOnNhd_expSeries (by norm_num) (abs_perturbCoeff_le hθ)
  have hG_an : AnalyticOnNhd ℝ (fun x : Fin s → ℝ => perturbFn θ (x b₀)) Set.univ :=
    analyticOnNhd_comp_proj b₀ hG1_an
  have hf_an : AnalyticOnNhd ℝ (witnessFn s hs Δ N θ) Set.univ :=
    (hP_an.add hS_an).add hG_an
  have hmpd : ∀ κ : Fin s → ℕ, ∀ x : Fin s → ℝ,
      mixedPartialDeriv κ (witnessFn s hs Δ N θ) x =
        (∏ b : Fin s, expReal (x b)) +
        (if ∀ b : Fin s, b ≠ b₀ → κ b = 0 then
          (if κ b₀ ≤
            N then Δ * ((N + 1 : ℕ) : ℝ) * ((N.descFactorial (κ b₀) : ℕ) : ℝ) *
            (x b₀) ^ (N - κ b₀) else 0)
         else 0) +
        (if ∀ b : Fin s, b ≠ b₀ → κ b = 0 then
          expSeries (fun j => perturbCoeff θ (j + κ b₀)) (x b₀)
         else 0) := by
    intro κ x
    have hlin : mixedPartialDeriv κ (witnessFn s hs Δ N θ) =
        fun y => mixedPartialDeriv κ (fun z => ∏ b : Fin s, expReal (z b)) y +
                 mixedPartialDeriv κ (fun z => Δ * ((N + 1 : ℕ) : ℝ) * (z b₀) ^ N) y +
                 mixedPartialDeriv κ (fun z => perturbFn θ (z b₀)) y := by
      have hPS_an : AnalyticOnNhd ℝ
          (fun z : Fin s → ℝ =>
            (∏ b : Fin s, expReal (z b)) + Δ * ((N + 1 : ℕ) : ℝ) * (z b₀) ^ N) Set.univ :=
        hP_an.add hS_an
      have h1 := mixedPartialDeriv_add κ hPS_an hG_an
      have h2 := mixedPartialDeriv_add κ hP_an hS_an
      ext y; change mixedPartialDeriv κ (fun z => ((∏ b : Fin s, expReal (z b)) +
        Δ * ((N + 1 : ℕ) : ℝ) * (z b₀) ^ N) + perturbFn θ (z b₀)) y = _
      rw [h1, h2]
    rw [hlin, mixedPartialDeriv_expProd κ,
      mixedPartialDeriv_comp_proj b₀ κ (analyticOnNhd_const_mul_pow _ N),
      mixedPartialDeriv_comp_proj b₀ κ hG1_an,
      iterate_deriv_const_mul_pow (κ b₀) N (Δ * ((N + 1 : ℕ) : ℝ))]
    have hG_iter : deriv^[κ b₀] (perturbFn θ) = expSeries (fun j => perturbCoeff θ (j + κ b₀)) := by
      rw [perturbFn_eq_expSeries hθ]
      exact iterate_deriv_expSeries (by norm_num) (abs_perturbCoeff_le hθ) (κ b₀)
    rw [hG_iter]
    split_ifs <;> rfl
  refine ⟨hf_an, ⟨(expReal 1) ^ s + Δ * ((N + 1).factorial : ℝ) + (1 / 2 : ℝ) * expReal 1, ?_, ?_⟩,
    ?_⟩
  · have h1 : 1 ≤ expReal 1 := one_le_expReal zero_le_one
    positivity
  · intro κ x hx
    rw [hmpd κ x]
    have hxb : ∀ b : Fin s, 0 ≤ x b ∧ x b ≤ 1 := fun b => hx b (Set.mem_univ b)
    have hP_nn : 0 ≤ ∏ b : Fin s, expReal (x b) :=
      Finset.prod_nonneg fun b _ => (zero_le_one.trans (one_le_expReal (hxb b).1))
    have hP_le : ∏ b : Fin s, expReal (x b) ≤ (expReal 1) ^ s := by
      calc ∏ b : Fin s, expReal (x b)
          ≤ ∏ _b : Fin s, expReal 1 := Finset.prod_le_prod₀
            (fun b _ => zero_le_one.trans (one_le_expReal (hxb b).1))
            (fun b _ => expReal_mono (hxb b).1 (hxb b).2)
        _ = (expReal 1) ^ s := by simp
    have hS_abs : |if ∀ b : Fin s, b ≠ b₀ → κ b = 0 then
          (if κ b₀ ≤
            N then Δ * ((N + 1 : ℕ) : ℝ) * ((N.descFactorial (κ b₀) : ℕ) : ℝ) *
            (x b₀) ^ (N - κ b₀) else 0)
         else 0| ≤ Δ * ((N + 1).factorial : ℝ) := by
      split_ifs with h1 h2
      · rw [abs_of_nonneg (by have := (hxb b₀).1; positivity)]
        have hdesc_le : N.descFactorial (κ b₀) ≤ N.factorial := by
          have hall : ∀ n m : ℕ, n.descFactorial m ≤ n.factorial := by
            intro n
            induction n with
            | zero => intro m; cases m <;> simp
            | succ n ih =>
              intro m
              cases m with
              | zero => exact Nat.factorial_pos (n + 1)
              | succ m =>
                rw [Nat.succ_descFactorial_succ, Nat.factorial_succ]
                exact Nat.mul_le_mul_left (n + 1) (ih m)
          exact hall N (κ b₀)
        have hfac_eq : ((N + 1).factorial : ℝ) = ((N + 1 : ℕ) : ℝ) * (N.factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
        have hpow_le : (x b₀) ^ (N - κ b₀) ≤ 1 := pow_le_one₀ (hxb b₀).1 (hxb b₀).2
        calc Δ * ((N + 1 : ℕ) : ℝ) * ((N.descFactorial (κ b₀) : ℕ) : ℝ) * (x b₀) ^ (N - κ b₀)
            ≤ Δ * ((N + 1 : ℕ) : ℝ) * (N.factorial : ℝ) * 1 := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast hdesc_le) (by
                positivity))
                hpow_le (pow_nonneg (hxb b₀).1 _) (by positivity)
          _ = Δ * ((N + 1).factorial : ℝ) := by rw [hfac_eq]; ring
      · rw [abs_zero]; positivity
      · rw [abs_zero]; positivity
    have hG_abs : |if ∀ b : Fin s, b ≠ b₀ → κ b = 0 then
          expSeries (fun j => perturbCoeff θ (j + κ b₀)) (x b₀)
         else 0| ≤ (1 / 2 : ℝ) * expReal 1 := by
      split_ifs
      · calc |expSeries (fun j => perturbCoeff θ (j + κ b₀)) (x b₀)|
            ≤ (1 / 2 : ℝ) * expReal |x b₀| :=
              abs_expSeries_le (by norm_num) (fun j => abs_perturbCoeff_le hθ _) (x b₀)
          _ = (1 / 2 : ℝ) * expReal (x b₀) := by rw [abs_of_nonneg (hxb b₀).1]
          _ ≤ (1 / 2 : ℝ) * expReal 1 :=
              mul_le_mul_of_nonneg_left (expReal_mono (hxb b₀).1 (hxb b₀).2) (by norm_num)
      · rw [abs_zero]; have := one_le_expReal zero_le_one; linarith
    calc |(∏ b : Fin s, expReal (x b)) +
            (if ∀ b : Fin s, b ≠ b₀ → κ b = 0 then
              (if κ b₀ ≤
                N then Δ * ((N + 1 : ℕ) : ℝ) * ((N.descFactorial (κ b₀) : ℕ) : ℝ) *
                (x b₀) ^ (N - κ b₀) else 0)
             else 0) +
            (if ∀ b : Fin s, b ≠ b₀ → κ b = 0 then
              expSeries (fun j => perturbCoeff θ (j + κ b₀)) (x b₀)
             else 0)|
        ≤ |(∏ b : Fin s, expReal (x b)) +
            (if ∀ b : Fin s, b ≠ b₀ → κ b = 0 then
              (if κ b₀ ≤
                N then Δ * ((N + 1 : ℕ) : ℝ) * ((N.descFactorial (κ b₀) : ℕ) : ℝ) *
                (x b₀) ^ (N - κ b₀) else 0)
             else 0)| +
          |if ∀ b : Fin s, b ≠ b₀ → κ b = 0 then
              expSeries (fun j => perturbCoeff θ (j + κ b₀)) (x b₀)
             else 0| := abs_add_le _ _
      _ ≤ |∏ b : Fin s, expReal (x b)| +
          |if ∀ b : Fin s, b ≠ b₀ → κ b = 0 then
              (if κ b₀ ≤
                N then Δ * ((N + 1 : ℕ) : ℝ) * ((N.descFactorial (κ b₀) : ℕ) : ℝ) *
                (x b₀) ^ (N - κ b₀) else 0)
             else 0| +
          |if ∀ b : Fin s, b ≠ b₀ → κ b = 0 then
              expSeries (fun j => perturbCoeff θ (j + κ b₀)) (x b₀)
             else 0| := add_le_add_left (abs_add_le _ _) _
      _ ≤ (expReal 1) ^ s + Δ * ((N + 1).factorial : ℝ) + (1 / 2 : ℝ) * expReal 1 := by
          rw [abs_of_nonneg hP_nn]; linarith
  · intro κ x hx
    rw [hmpd κ x]
    have hxb : ∀ b : Fin s, 0 ≤ x b ∧ x b ≤ 1 := fun b => hx b (Set.mem_univ b)
    have hP_ge : expReal (x b₀) ≤ ∏ b : Fin s, expReal (x b) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun b => expReal (x b)) (Finset.mem_univ b₀)]
      have hrest : 1 ≤ ∏ b ∈ Finset.univ.erase b₀, expReal (x b) := by
        have haux : ∀ S : Finset (Fin s), 1 ≤ ∏ b ∈ S, expReal (x b) := by
          intro S; classical
          induction S using Finset.induction_on with
          | empty => simp
          | insert a S ha ih =>
            rw [Finset.prod_insert ha]
            have h1 := one_le_expReal (hxb a).1
            nlinarith
        exact haux _
      have he0 : 0 ≤ expReal (x b₀) := zero_le_one.trans (one_le_expReal (hxb b₀).1)
      nlinarith
    have hS_nn : 0 ≤ if ∀ b : Fin s, b ≠ b₀ → κ b = 0 then
          (if κ b₀ ≤
            N then Δ * ((N + 1 : ℕ) : ℝ) * ((N.descFactorial (κ b₀) : ℕ) : ℝ) *
            (x b₀) ^ (N - κ b₀) else 0)
         else 0 := by
      split_ifs
      · have := (hxb b₀).1; positivity
      · exact le_rfl
      · exact le_rfl
    have hG_ge : -((1 / 2 : ℝ) * expReal (x b₀)) ≤
        if ∀ b : Fin s, b ≠ b₀ → κ b = 0 then
          expSeries (fun j => perturbCoeff θ (j + κ b₀)) (x b₀)
        else 0 := by
      split_ifs
      · have habs := abs_expSeries_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (fun j => abs_perturbCoeff_le hθ (j + κ b₀)) (x b₀)
        rw [abs_of_nonneg (hxb b₀).1] at habs
        linarith [(abs_le.mp habs).1]
      · have := one_le_expReal (hxb b₀).1; linarith
    have he1 : 1 ≤ expReal (x b₀) := one_le_expReal (hxb b₀).1
    linarith

/-! #### Exact `nnIntegral` and `unitCubeIntegral` Evaluation -/

lemma ennreal_div_div_nat (a : ℝ≥0∞) {m n : ℕ} (hm : m ≠ 0) (_hn : n ≠ 0) :
    a / (m : ℝ≥0∞) / (n : ℝ≥0∞) = a / ((m * n : ℕ) : ℝ≥0∞) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr hm)) (Or.inl (ENNReal.natCast_ne_top m))]

/-- Halving identity `2 * probExpect μ (g / 2) = probExpect μ g` for `[0, 1]`-valued functions. -/
lemma probExpect_div_two {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {g : α → ℝ≥0∞} (hg : IsUnitMeasurable g) :
    (2 : ℝ≥0∞) * probExpect μ (fun x => g x / 2) = probExpect μ g := by
  have hg2 : IsUnitMeasurable (fun x => g x / 2) := by
    refine ⟨fun x => (ENNReal.div_le_of_le_mul (by
        calc g x ≤ 1 := hg.1 x
          _ ≤ 1 * 2 := by norm_num)),
      fun c => ?_, fun c => ?_⟩
    · have heq : {x | c ≤ g x / 2} = {x | c * 2 ≤ g x} := by
        ext x; simp only [Set.mem_ofPred_eq]
        rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      rw [heq]; exact hg.2.1 _
    · have heq : {x | c < g x / 2} = {x | c * 2 < g x} := by
        ext x; simp only [Set.mem_ofPred_eq]
        rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      rw [heq]; exact hg.2.2 _
  have hstep : ∀ n : ℕ, (2 : ℝ≥0∞) * dyadicL (n + 1) μ (fun x => g x / 2) = dyadicL n μ g := by
    intro n
    unfold dyadicL
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ, mul_two]
    rw [hpow, Finset.sum_range_add]
    have hzero : ∑ k ∈ Finset.range (2 ^ n),
        μ {x | ((2 ^ n + k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n + 2 ^ n : ℕ) : ℝ≥0∞) ≤ g x / 2} = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hempty : {x | ((2 ^ n + k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n + 2 ^ n : ℕ) : ℝ≥0∞) ≤ g x / 2} =
        ∅ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        rw [← hpow]
        have h1 : (1 : ℝ≥0∞) / 2 < ((2 ^ n + k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ (n + 1) : ℕ) : ℝ≥0∞) := by
          have h12 : (1 : ℝ≥0∞) / 2 = ((2 ^ n : ℕ) : ℝ≥0∞) / ((2 ^ (n + 1) : ℕ) : ℝ≥0∞) := by
            rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat, div_eq_mul_inv, one_mul, div_eq_mul_inv,
              ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
              mul_left_comm ((2 ^ n : ℕ) : ℝ≥0∞),
              ENNReal.mul_inv_cancel (ennreal_two_pow_ne_zero n) (ennreal_two_pow_ne_top n),
                mul_one]
          rw [h12]
          exact ennreal_div_lt_div_of_lt (by omega : 2 ^ n < 2 ^ n + k + 1) (n + 1)
        exact lt_of_le_of_lt (ENNReal.div_le_div_right (hg.1 x) 2) h1
      rw [hempty, μ.empty]
    rw [hzero, add_zero]
    have hlow : ∀ k ∈ Finset.range (2 ^ n),
        μ {x | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n + 2 ^ n : ℕ) : ℝ≥0∞) ≤ g x / 2} =
        μ {x | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ g x} := by
      intro k _
      congr 1; ext x; simp only [Set.mem_ofPred_eq]
      rw [← hpow, ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      have heq : ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ (n + 1) : ℕ) : ℝ≥0∞) * 2 =
          ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) := by
        rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat, div_eq_mul_inv,
          ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
          mul_assoc, mul_assoc, mul_comm ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ (2 : ℝ≥0∞),
          ← mul_assoc (2 : ℝ≥0∞)⁻¹, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
          one_mul, div_eq_mul_inv]
      rw [heq]
    rw [Finset.sum_congr rfl hlow, ← hpow, pow_succ', Nat.cast_mul, Nat.cast_ofNat,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      ← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  unfold probExpect
  rw [ENNReal.mul_iSup]
  apply le_antisymm
  · refine iSup_le fun n => ?_
    calc (2 : ℝ≥0∞) * dyadicL n μ (fun x => g x / 2)
        ≤ (2 : ℝ≥0∞) * dyadicL (n + 1) μ (fun x => g x / 2) :=
          mul_le_mul_right (dyadicL_mono_step n μ hg2) 2
      _ = dyadicL n μ g := hstep n
      _ ≤ ⨆ m, dyadicL m μ g := le_iSup (fun m => dyadicL m μ g) n
  · refine iSup_le fun n => ?_
    rw [← hstep n]
    exact le_iSup (fun m => (2 : ℝ≥0∞) * dyadicL m μ (fun x => g x / 2)) (n + 1)

lemma probExpect_div_two_pow {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    (d : ℕ) {g : α → ℝ≥0∞} (hg : IsUnitMeasurable g) :
    ((2 ^ d : ℕ) : ℝ≥0∞) * probExpect μ (fun x => g x / ((2 ^ d : ℕ) : ℝ≥0∞)) = probExpect μ g := by
  induction d generalizing g with
  | zero => simp
  | succ d ih =>
    have hg2 : IsUnitMeasurable (fun x => g x / 2) := by
      refine ⟨fun x => ENNReal.div_le_of_le_mul (by
          calc g x ≤ 1 := hg.1 x
            _ ≤ 1 * 2 := by norm_num),
        fun c => ?_, fun c => ?_⟩
      · have : {x | c ≤ g x / 2} = {x | c * 2 ≤ g x} := by
          ext x; simp only [Set.mem_ofPred_eq]
          exact ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))
        rw [this]; exact hg.2.1 _
      · have : {x | c < g x / 2} = {x | c * 2 < g x} := by
          ext x; simp only [Set.mem_ofPred_eq]
          exact ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (by norm_num))
        rw [this]; exact hg.2.2 _
    have hdiv : (fun x => g x / ((2 ^ (d + 1) : ℕ) : ℝ≥0∞)) =
        fun x => (g x / 2) / ((2 ^ d : ℕ) : ℝ≥0∞) := by
      ext x
      rw [pow_succ', show ((2 : ℝ≥0∞)) = ((2 : ℕ) : ℝ≥0∞) from rfl,
        ennreal_div_div_nat (g x) (by norm_num) (pow_ne_zero d (by norm_num))]
    rw [hdiv, pow_succ', Nat.cast_mul, Nat.cast_ofNat, mul_assoc, ih hg2, probExpect_div_two μ hg]

lemma isUnitMeasurable_div_two_pow {α : Type*} [MeasurableSpace α]
    {f : α → ℝ≥0∞} {K : ℕ}
    (hle : ∀ x, f x ≤ ((2 ^ K : ℕ) : ℝ≥0∞))
    (hm1 : ∀ c : ℝ≥0∞, MeasurableSet {x | c ≤ f x})
    (hm2 : ∀ c : ℝ≥0∞, MeasurableSet {x | c < f x}) :
    IsUnitMeasurable (fun x => f x / ((2 ^ K : ℕ) : ℝ≥0∞)) := by
  have hnz := ennreal_two_pow_ne_zero K
  have hnt := ennreal_two_pow_ne_top K
  refine ⟨fun x => ENNReal.div_le_of_le_mul (by simpa using hle x), fun c => ?_, fun c => ?_⟩
  · have : {x | c ≤ f x / ((2 ^ K : ℕ) : ℝ≥0∞)} = {x | c * ((2 ^ K : ℕ) : ℝ≥0∞) ≤ f x} := by
      ext x; simp only [Set.mem_ofPred_eq]
      exact ENNReal.le_div_iff_mul_le (Or.inl hnz) (Or.inl hnt)
    rw [this]; exact hm1 _
  · have : {x | c < f x / ((2 ^ K : ℕ) : ℝ≥0∞)} = {x | c * ((2 ^ K : ℕ) : ℝ≥0∞) < f x} := by
      ext x; simp only [Set.mem_ofPred_eq]
      exact ENNReal.lt_div_iff_mul_lt (Or.inl hnz) (Or.inl hnt)
    rw [this]; exact hm2 _

lemma isUnitMeasurable_min_one_div_two_pow {α : Type*} [MeasurableSpace α]
    {f : α → ℝ≥0∞} (K : ℕ)
    (hm1 : ∀ c : ℝ≥0∞, MeasurableSet {x | c ≤ f x})
    (hm2 : ∀ c : ℝ≥0∞, MeasurableSet {x | c < f x}) :
    IsUnitMeasurable (fun x => min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞))) := by
  have hnz := ennreal_two_pow_ne_zero K
  have hnt := ennreal_two_pow_ne_top K
  refine ⟨fun _ => min_le_left _ _, fun c => ?_, fun c => ?_⟩
  · by_cases hc1 : c ≤ 1
    · have : {x | c ≤ min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞))} = {x | c * ((2 ^ K : ℕ) : ℝ≥0∞) ≤ f x} :=
        by
        ext x; simp only [Set.mem_ofPred_eq, le_min_iff, hc1, true_and]
        exact ENNReal.le_div_iff_mul_le (Or.inl hnz) (Or.inl hnt)
      rw [this]; exact hm1 _
    · have : {x | c ≤ min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞))} = ∅ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        exact lt_of_le_of_lt (min_le_left _ _) (not_le.mp hc1)
      rw [this]; exact MeasurableSet.empty
  · by_cases hc1 : c < 1
    · have : {x | c < min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞))} = {x | c * ((2 ^ K : ℕ) : ℝ≥0∞) < f x} :=
        by
        ext x; simp only [Set.mem_ofPred_eq, lt_min_iff, hc1, true_and]
        exact ENNReal.lt_div_iff_mul_lt (Or.inl hnz) (Or.inl hnt)
      rw [this]; exact hm2 _
    · have : {x | c < min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞))} = ∅ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        exact le_trans (min_le_left _ _) (not_lt.mp hc1)
      rw [this]; exact MeasurableSet.empty

lemma ofReal_measurable_level_sets {α : Type*} [MeasurableSpace α] {h : α → ℝ} (hh : Measurable h) :
    (∀ c : ℝ≥0∞, MeasurableSet {x | c ≤ ENNReal.ofReal (h x)}) ∧
    (∀ c : ℝ≥0∞, MeasurableSet {x | c < ENNReal.ofReal (h x)}) := by
  constructor
  · intro c
    by_cases hc0 : c = 0
    · subst hc0; simp
    · by_cases hct : c = ⊤
      · subst hct
        have : {x | (⊤ : ℝ≥0∞) ≤ ENNReal.ofReal (h x)} = ∅ := by
          ext x; simp [top_le_iff, ENNReal.ofReal_ne_top]
        rw [this]; exact MeasurableSet.empty
      · have heq : {x | c ≤ ENNReal.ofReal (h x)} = h ⁻¹' Set.Ici c.toReal := by
          ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici]
          constructor
          · intro hle
            by_contra hlt; push Not at hlt
            have := (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hc0 hct)).mpr hlt
            rw [ENNReal.ofReal_toReal hct] at this
            exact not_lt_of_ge hle this
          · intro hge
            rw [← ENNReal.ofReal_toReal hct]
            exact ENNReal.ofReal_le_ofReal hge
        rw [heq]; exact hh (measurableSet_Ici_real c.toReal)
  · intro c
    by_cases hct : c = ⊤
    · subst hct; simp
    · have heq : {x | c < ENNReal.ofReal (h x)} = h ⁻¹' Set.Ioi c.toReal := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi]
        constructor
        · intro hlt
          by_contra hle; push Not at hle
          have := ENNReal.ofReal_le_ofReal hle
          rw [ENNReal.ofReal_toReal hct] at this
          exact not_le_of_gt hlt this
        · intro hgt
          have hpos : 0 < h x := lt_of_le_of_lt ENNReal.toReal_nonneg hgt
          rw [← ENNReal.ofReal_toReal hct]
          exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hgt
      rw [heq]; exact hh (measurableSet_Ioi_real c.toReal)

/-- For a function bounded by `2^K₀`, `nnIntegral` collapses to a single `probExpect`. -/
lemma nnIntegral_eq_of_le_pow {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {f : α → ℝ≥0∞} {K₀ : ℕ}
    (hle : ∀ x, f x ≤ ((2 ^ K₀ : ℕ) : ℝ≥0∞))
    (hm1 : ∀ c : ℝ≥0∞, MeasurableSet {x | c ≤ f x})
    (hm2 : ∀ c : ℝ≥0∞, MeasurableSet {x | c < f x}) :
    nnIntegral μ f = ((2 ^ K₀ : ℕ) : ℝ≥0∞) * probExpect μ (fun x => f x / ((2 ^ K₀ : ℕ) : ℝ≥0∞)) :=
      by
  have hg0 : IsUnitMeasurable (fun x => f x / ((2 ^ K₀ : ℕ) : ℝ≥0∞)) :=
    isUnitMeasurable_div_two_pow hle hm1 hm2
  have hmin0 : (fun x => min 1 (f x / ((2 ^ K₀ : ℕ) : ℝ≥0∞))) = fun x =>
    f x / ((2 ^ K₀ : ℕ) : ℝ≥0∞) := by
    ext x; exact min_eq_right (hg0.1 x)
  unfold nnIntegral
  apply le_antisymm
  · refine iSup_le fun K => ?_
    by_cases hK : K ≤ K₀
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hK
      have hmK := isUnitMeasurable_min_one_div_two_pow K hm1 hm2
      have hpoint : ∀ x, min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) / ((2 ^ d : ℕ) : ℝ≥0∞) ≤
          f x / ((2 ^ (K + d) : ℕ) : ℝ≥0∞) := by
        intro x
        calc min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) / ((2 ^ d : ℕ) : ℝ≥0∞)
            ≤ (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) / ((2 ^ d : ℕ) : ℝ≥0∞) :=
              ENNReal.div_le_div_right (min_le_right _ _) _
          _ = f x / ((2 ^ (K + d) : ℕ) : ℝ≥0∞) := by
              rw [ennreal_div_div_nat (f x) (pow_ne_zero K (by norm_num)) (pow_ne_zero d (by
                norm_num)),
                ← pow_add]
      have hdiv_m :
        IsUnitMeasurable (fun x => min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) / ((2 ^ d : ℕ) : ℝ≥0∞)) :=
        isUnitMeasurable_div_two_pow (fun x => (hmK.1 x).trans (by
          exact_mod_cast Nat.one_le_two_pow))
          (fun c => hmK.2.1 c) (fun c => hmK.2.2 c)
      calc ((2 ^ K : ℕ) : ℝ≥0∞) * probExpect μ (fun x => min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)))
          = ((2 ^ K : ℕ) : ℝ≥0∞) * (((2 ^ d : ℕ) : ℝ≥0∞) *
              probExpect μ (fun x => min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) / ((2 ^ d : ℕ) : ℝ≥0∞))) :=
                by
            rw [probExpect_div_two_pow μ d hmK]
        _ = ((2 ^ (K + d) : ℕ) : ℝ≥0∞) *
              probExpect μ (fun x => min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) / ((2 ^ d : ℕ) : ℝ≥0∞)) :=
                by
            rw [← mul_assoc, ← Nat.cast_mul, ← pow_add]
        _ ≤ ((2 ^ (K + d) : ℕ) : ℝ≥0∞) *
          probExpect μ (fun x => f x / ((2 ^ (K + d) : ℕ) : ℝ≥0∞)) := by
            gcongr; exact probExpect_mono μ hdiv_m hg0 hpoint
    · push Not at hK
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hK.le
      have hminK : (fun x => min 1 (f x / ((2 ^ (K₀ + d) : ℕ) : ℝ≥0∞))) =
          fun x => (f x / ((2 ^ K₀ : ℕ) : ℝ≥0∞)) / ((2 ^ d : ℕ) : ℝ≥0∞) := by
        ext x
        have hle1 : f x / ((2 ^ (K₀ + d) : ℕ) : ℝ≥0∞) ≤ 1 := by
          refine ENNReal.div_le_of_le_mul ?_
          rw [one_mul]
          exact (hle x).trans (by
            exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right K₀ d))
        rw [min_eq_right hle1, pow_add,
          ennreal_div_div_nat (f x) (pow_ne_zero K₀ (by norm_num)) (pow_ne_zero d (by norm_num))]
      rw [hminK, pow_add, Nat.cast_mul, mul_assoc, probExpect_div_two_pow μ d hg0]
  · rw [← hmin0]
    exact le_iSup (fun K : ℕ =>
      ((2 ^ K : ℕ) : ℝ≥0∞) * probExpect μ (fun x => min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)))) K₀

/-- Almost-everywhere agreement implies equal `probExpect`. -/
lemma probExpect_congr_ae {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {f g : α → ℝ≥0∞} (hf : IsUnitMeasurable f) (hg : IsUnitMeasurable g)
    {S : Set α} (hS : MeasurableSet S) (hSc : μ Sᶜ = 0) (heq : ∀ x ∈ S, f x = g x) :
    probExpect μ f = probExpect μ g := by
  have hL : ∀ n, dyadicL n μ f = dyadicL n μ g := by
    intro n
    unfold dyadicL
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    let A := {x | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ f x}
    let B := {x | ((k + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ g x}
    have hAm : MeasurableSet A := hf.2.1 _
    have hBm : MeasurableSet B := hg.2.1 _
    have hAB : A ∩ S = B ∩ S := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, A, B]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by rwa [← heq x h2], h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨by rwa [heq x h2], h2⟩
    have hsplitA : μ A = μ (A ∩ S) := by
      have hsp : A = (A ∩ S) ∪ (A ∩ Sᶜ) := by ext x; by_cases hx : x ∈ S <;> simp
      conv_lhs => rw [hsp]
      rw [μ.union_disjoint (hAm.inter hS) (hAm.inter hS.compl)
        (by rw [Set.disjoint_left]; rintro x ⟨_, h1⟩ ⟨_, h2⟩; exact h2 h1)]
      have h0 : μ (A ∩ Sᶜ) = 0 :=
        le_antisymm ((μ.mono (hAm.inter hS.compl) hS.compl Set.inter_subset_right).trans_eq hSc)
          (zero_le)
      rw [h0, add_zero]
    have hsplitB : μ B = μ (B ∩ S) := by
      have hsp : B = (B ∩ S) ∪ (B ∩ Sᶜ) := by ext x; by_cases hx : x ∈ S <;> simp
      conv_lhs => rw [hsp]
      rw [μ.union_disjoint (hBm.inter hS) (hBm.inter hS.compl)
        (by rw [Set.disjoint_left]; rintro x ⟨_, h1⟩ ⟨_, h2⟩; exact h2 h1)]
      have h0 : μ (B ∩ Sᶜ) = 0 :=
        le_antisymm ((μ.mono (hBm.inter hS.compl) hS.compl Set.inter_subset_right).trans_eq hSc)
          (zero_le)
      rw [h0, add_zero]
    rw [hsplitA, hsplitB, hAB]
  unfold probExpect; exact iSup_congr hL

lemma nnIntegral_congr_ae {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {f g : α → ℝ≥0∞}
    (hf1 : ∀ c, MeasurableSet {x | c ≤ f x}) (hf2 : ∀ c, MeasurableSet {x | c < f x})
    (hg1 : ∀ c, MeasurableSet {x | c ≤ g x}) (hg2 : ∀ c, MeasurableSet {x | c < g x})
    {S : Set α} (hS : MeasurableSet S) (hSc : μ Sᶜ = 0) (heq : ∀ x ∈ S, f x = g x) :
    nnIntegral μ f = nnIntegral μ g := by
  unfold nnIntegral
  refine iSup_congr fun K => ?_
  congr 1
  exact probExpect_congr_ae μ (isUnitMeasurable_min_one_div_two_pow K hf1 hf2)
    (isUnitMeasurable_min_one_div_two_pow K hg1 hg2) hS hSc fun x hx => by rw [heq x hx]

lemma nnIntegral_mono {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {f g : α → ℝ≥0∞}
    (hf1 : ∀ c, MeasurableSet {x | c ≤ f x}) (hf2 : ∀ c, MeasurableSet {x | c < f x})
    (hg1 : ∀ c, MeasurableSet {x | c ≤ g x}) (hg2 : ∀ c, MeasurableSet {x | c < g x})
    (hle : ∀ x, f x ≤ g x) :
    nnIntegral μ f ≤ nnIntegral μ g := by
  unfold nnIntegral
  refine iSup_le fun K => le_trans ?_ (le_iSup _ K)
  gcongr
  exact probExpect_mono μ (isUnitMeasurable_min_one_div_two_pow K hf1 hf2)
    (isUnitMeasurable_min_one_div_two_pow K hg1 hg2) fun x =>
      min_le_min_left 1 (ENNReal.div_le_div_right (hle x) _)

lemma nnIntegral_zero {α : Type*} [MeasurableSpace α] (μ : ProbMeas α) :
    nnIntegral μ (fun _ => 0) = 0 := by
  rw [nnIntegral_eq_of_le_pow (K₀ :=
    0) μ (fun _ => zero_le) (fun c => by by_cases h : c = 0 <;> simp [h])
    (fun c => by simp)]
  simp [probExpect_const μ 0 (zero_le)]

lemma nnIntegral_const_ofReal {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {c : ℝ} (_hc : 0 ≤ c) :
    nnIntegral μ (fun _ => ENNReal.ofReal c) = ENNReal.ofReal c := by
  obtain ⟨K, hK⟩ := exists_nat_ge c
  have hle : c ≤ ((2 ^ K : ℕ) : ℝ) := hK.trans (by exact_mod_cast Nat.lt_two_pow_self.le)
  have hle_e : ENNReal.ofReal c ≤ ((2 ^ K : ℕ) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hle
  have hm := ofReal_measurable_level_sets (h := fun _ : α => c) measurable_const
  rw [nnIntegral_eq_of_le_pow (K₀ := K) μ (fun _ => hle_e) hm.1 hm.2]
  have hd_le : ENNReal.ofReal c / ((2 ^ K : ℕ) : ℝ≥0∞) ≤ 1 :=
    ENNReal.div_le_of_le_mul (by simpa using hle_e)
  rw [probExpect_const μ _ hd_le, mul_comm,
    ENNReal.div_mul_cancel (ennreal_two_pow_ne_zero K) (ennreal_two_pow_ne_top K)]

lemma nnIntegral_add_ofReal {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g)
    {M : ℝ} (_hM : 0 ≤ M) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_le : ∀ x, f x ≤ M) (hg_le : ∀ x, g x ≤ M) :
    nnIntegral μ (fun x => ENNReal.ofReal (f x + g x)) =
      nnIntegral μ (fun x => ENNReal.ofReal (f x)) +
      nnIntegral μ (fun x => ENNReal.ofReal (g x)) := by
  obtain ⟨K, hK⟩ := exists_nat_ge (2 * M)
  have h2K : 2 * M ≤ ((2 ^ K : ℕ) : ℝ) := hK.trans (by exact_mod_cast Nat.lt_two_pow_self.le)
  have hmf := ofReal_measurable_level_sets hf
  have hmg := ofReal_measurable_level_sets hg
  have hmfg := ofReal_measurable_level_sets (measurable_add_real hf hg)
  have hfK : ∀ x, ENNReal.ofReal (f x) ≤ ((2 ^ K : ℕ) : ℝ≥0∞) := fun x => by
    rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal (by linarith [hf_le x])
  have hgK : ∀ x, ENNReal.ofReal (g x) ≤ ((2 ^ K : ℕ) : ℝ≥0∞) := fun x => by
    rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal (by linarith [hg_le x])
  have hfgK : ∀ x, ENNReal.ofReal (f x + g x) ≤ ((2 ^ K : ℕ) : ℝ≥0∞) := fun x => by
    rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal (by linarith [hf_le x, hg_le x])
  rw [nnIntegral_eq_of_le_pow (K₀ := K) μ hfgK hmfg.1 hmfg.2,
      nnIntegral_eq_of_le_pow (K₀ := K) μ hfK hmf.1 hmf.2,
      nnIntegral_eq_of_le_pow (K₀ := K) μ hgK hmg.1 hmg.2, ← mul_add]
  congr 1
  have hfun : (fun x => ENNReal.ofReal (f x + g x) / ((2 ^ K : ℕ) : ℝ≥0∞)) =
      fun x => ENNReal.ofReal (f x) / ((2 ^ K : ℕ) : ℝ≥0∞) +
        ENNReal.ofReal (g x) / ((2 ^ K : ℕ) : ℝ≥0∞) := by
    ext x; rw [ENNReal.ofReal_add (hf_nn x) (hg_nn x), ENNReal.add_div]
  rw [hfun]
  refine probExpect_add_of_le_one μ (isUnitMeasurable_div_two_pow hfK hmf.1 hmf.2)
    (isUnitMeasurable_div_two_pow hgK hmg.1 hmg.2) fun x => ?_
  rw [← ENNReal.add_div, ← ENNReal.ofReal_add (hf_nn x) (hg_nn x)]
  exact ENNReal.div_le_of_le_mul (by simpa using hfgK x)

lemma nnIntegral_finset_sum_ofReal {α ι : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    (I : Finset ι) (f : ι → α → ℝ)
    (hm : ∀ i ∈ I, Measurable (f i))
    (hnn : ∀ i ∈ I, ∀ x, 0 ≤ f i x)
    (hbdd : ∀ i ∈ I, ∃ M : ℝ, 0 ≤ M ∧ ∀ x, f i x ≤ M) :
    nnIntegral μ (fun x => ENNReal.ofReal (∑ i ∈ I, f i x)) =
      ∑ i ∈ I, nnIntegral μ (fun x => ENNReal.ofReal (f i x)) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using nnIntegral_zero μ
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hms : Measurable (fun x => ∑ i ∈ s, f i x) :=
      measurable_finset_sum_real s f fun i hi => hm i (Finset.mem_insert_of_mem hi)
    have hnns : ∀ x, 0 ≤ ∑ i ∈ s, f i x := fun x =>
      Finset.sum_nonneg fun i hi => hnn i (Finset.mem_insert_of_mem hi) x
    obtain ⟨Ma, hMa, hfa⟩ := hbdd a (Finset.mem_insert_self a s)
    have hMs : ∃ Ms : ℝ, 0 ≤ Ms ∧ ∀ x, ∑ i ∈ s, f i x ≤ Ms := by
      refine ⟨∑ i ∈ s, if h : i ∈ s then (hbdd i (Finset.mem_insert_of_mem h)).choose else 0,
        Finset.sum_nonneg fun i hi =>
          by rw [dite_eq_left hi]; exact (hbdd i (Finset.mem_insert_of_mem hi)).choose_spec.1,
        fun x => Finset.sum_le_sum fun i hi => by
          rw [dite_eq_left hi]; exact (hbdd i (Finset.mem_insert_of_mem hi)).choose_spec.2 x⟩
    obtain ⟨Ms, hMs0, hfs⟩ := hMs
    rw [nnIntegral_add_ofReal μ (hm a (Finset.mem_insert_self a s)) hms (M := max Ma Ms)
      (le_max_of_le_left hMa) (hnn a (Finset.mem_insert_self a s)) hnns
      (fun x => (hfa x).trans (le_max_left _ _)) (fun x => (hfs x).trans (le_max_right _ _)),
      ih (fun i hi => hm i (Finset.mem_insert_of_mem hi))
         (fun i hi => hnn i (Finset.mem_insert_of_mem hi))
         (fun i hi => hbdd i (Finset.mem_insert_of_mem hi))]

lemma nnIntegral_const_mul_ofReal {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {c : ℝ} (hc : 0 ≤ c) {f : α → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : 0 ≤ M) (hf_nn : ∀ x, 0 ≤ f x) (hf_le : ∀ x, f x ≤ M) :
    nnIntegral μ (fun x => ENNReal.ofReal (c * f x)) =
      ENNReal.ofReal c * nnIntegral μ (fun x => ENNReal.ofReal (f x)) := by
  -- First prove for dyadic rationals `m / 2^k`
  have hnat : ∀ m : ℕ, nnIntegral μ (fun x => ENNReal.ofReal ((m : ℝ) * f x)) =
      (m : ℝ≥0∞) * nnIntegral μ (fun x => ENNReal.ofReal (f x)) := by
    intro m
    induction m with
    | zero => simpa using nnIntegral_zero μ
    | succ m ih =>
      have heq : (fun x => ENNReal.ofReal (((m + 1 : ℕ) : ℝ) * f x)) =
          fun x => ENNReal.ofReal ((m : ℝ) * f x + f x) := by
        ext x; congr 1; push_cast; ring
      rw [heq,
        nnIntegral_add_ofReal μ (measurable_const_mul_real (m : ℝ) hf) hf (M :=
        ((m + 1 : ℕ) : ℝ) * M)
        (by positivity) (fun x => mul_nonneg (Nat.cast_nonneg m) (hf_nn x)) hf_nn
        (fun x => by
          have : (m : ℝ) * f x ≤ ((m + 1 : ℕ) : ℝ) * M := by
            exact mul_le_mul (by exact_mod_cast Nat.le_succ m) (hf_le x) (hf_nn x) (by positivity)
          exact this)
        (fun x => by
          have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
          nlinarith [hf_le x]),
        ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  have hdiv2 : ∀ (k : ℕ) (g : α → ℝ) (_ : Measurable g) (Mg : ℝ) (_ : 0 ≤ Mg)
      (_ : ∀ x, 0 ≤ g x) (_ : ∀ x, g x ≤ Mg),
      nnIntegral μ (fun x => ENNReal.ofReal (g x / ((2 ^ k : ℕ) : ℝ))) =
        ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ * nnIntegral μ (fun x => ENNReal.ofReal (g x)) := by
    intro k g hg Mg hMg hgnn hgle
    obtain ⟨K, hK⟩ := exists_nat_ge Mg
    have h2K : Mg ≤ ((2 ^ K : ℕ) : ℝ) := hK.trans (by exact_mod_cast Nat.lt_two_pow_self.le)
    have hmg := ofReal_measurable_level_sets hg
    have hmgk := ofReal_measurable_level_sets (measurable_div_const_real ((2 ^ k : ℕ) : ℝ) hg)
    have hgK : ∀ x, ENNReal.ofReal (g x) ≤ ((2 ^ K : ℕ) : ℝ≥0∞) := fun x => by
      rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal ((hgle x).trans h2K)
    have hgkK : ∀ x, ENNReal.ofReal (g x / ((2 ^ k : ℕ) : ℝ)) ≤ ((2 ^ K : ℕ) : ℝ≥0∞) := fun x => by
      rw [← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal ?_
      have hge1 : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
      exact (div_le_self (hgnn x) hge1).trans ((hgle x).trans h2K)
    rw [nnIntegral_eq_of_le_pow (K₀ := K) μ hgkK hmgk.1 hmgk.2,
        nnIntegral_eq_of_le_pow (K₀ := K) μ hgK hmg.1 hmg.2]
    have hfun : (fun x => ENNReal.ofReal (g x / ((2 ^ k : ℕ) : ℝ)) / ((2 ^ K : ℕ) : ℝ≥0∞)) =
        fun x => (ENNReal.ofReal (g x) / ((2 ^ K : ℕ) : ℝ≥0∞)) / ((2 ^ k : ℕ) : ℝ≥0∞) := by
      ext x
      rw [ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ)),
        ENNReal.ofReal_natCast,
        ennreal_div_div_nat _ (pow_ne_zero k (by norm_num)) (pow_ne_zero K (by norm_num)),
        ennreal_div_div_nat _ (pow_ne_zero K (by norm_num)) (pow_ne_zero k (by norm_num)),
        Nat.mul_comm]
    rw [hfun]
    have hmul := probExpect_div_two_pow μ k (isUnitMeasurable_div_two_pow hgK hmg.1 hmg.2)
    have hnz := ennreal_two_pow_ne_zero k
    have hnt := ennreal_two_pow_ne_top k
    have hinv :
      probExpect μ (fun x => (ENNReal.ofReal (g x) / ((2 ^ K : ℕ) : ℝ≥0∞)) / ((2 ^ k : ℕ) : ℝ≥0∞)) =
        ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ *
          probExpect μ (fun x => ENNReal.ofReal (g x) / ((2 ^ K : ℕ) : ℝ≥0∞)) := by
      rw [← hmul, ← mul_assoc, ENNReal.inv_mul_cancel hnz hnt, one_mul]
    rw [hinv]; ring
  have hdyad : ∀ m k : ℕ,
      nnIntegral μ (fun x => ENNReal.ofReal (((m : ℝ) / ((2 ^ k : ℕ) : ℝ)) * f x)) =
      ENNReal.ofReal ((m : ℝ) / ((2 ^ k : ℕ) : ℝ)) *
        nnIntegral μ (fun x => ENNReal.ofReal (f x)) := by
    intro m k
    have hfun : (fun x => ENNReal.ofReal (((m : ℝ) / ((2 ^ k : ℕ) : ℝ)) * f x)) =
        fun x => ENNReal.ofReal (((m : ℝ) * f x) / ((2 ^ k : ℕ) : ℝ)) := by
      ext x; congr 1; ring
    rw [hfun,
      hdiv2 k (fun x => (m : ℝ) * f x) (measurable_const_mul_real (m : ℝ) hf) ((m : ℝ) * M) (by
      positivity)
      (fun x => mul_nonneg (Nat.cast_nonneg m) (hf_nn x))
      (fun x => mul_le_mul_of_nonneg_left (hf_le x) (Nat.cast_nonneg m)),
      hnat m, ← mul_assoc, ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ)),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, div_eq_mul_inv, mul_comm ((m : ℝ≥0∞))]
  -- Sandwich `c` between dyadic rationals `m / 2^k ≤ c ≤ (m + 1) / 2^k`
  have hf_int_le : nnIntegral μ (fun x => ENNReal.ofReal (f x)) ≤ ENNReal.ofReal M := by
    have hm1 := ofReal_measurable_level_sets hf
    have hm2 := ofReal_measurable_level_sets (h := fun _ : α => M) measurable_const
    exact (nnIntegral_mono μ hm1.1 hm1.2 hm2.1 hm2.2 fun x =>
      ENNReal.ofReal_le_ofReal (hf_le x)).trans_eq
      (nnIntegral_const_ofReal μ hM)
  have happrox : ∀ ε : ℝ, 0 < ε →
      nnIntegral μ (fun x => ENNReal.ofReal (c * f x)) ≤
        ENNReal.ofReal c * nnIntegral μ (fun x => ENNReal.ofReal (f x)) + ENNReal.ofReal ε ∧
      ENNReal.ofReal c * nnIntegral μ (fun x => ENNReal.ofReal (f x)) ≤
        nnIntegral μ (fun x => ENNReal.ofReal (c * f x)) + ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt ((M + 1) / ε)
    have h2k_gt : (M + 1) / ε < ((2 ^ k : ℕ) : ℝ) := lt_of_lt_of_le hk (by
      exact_mod_cast Nat.lt_two_pow_self.le)
    have h2k_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
    have hstep_lt : M / ((2 ^ k : ℕ) : ℝ) < ε := by
      have h1 : M + 1 < ((2 ^ k : ℕ) : ℝ) * ε := (div_lt_iff₀ hε).mp h2k_gt
      rw [div_lt_iff₀ h2k_pos]; linarith
    let m : ℕ := Nat.floor (c * ((2 ^ k : ℕ) : ℝ))
    have hlo : (m : ℝ) / ((2 ^ k : ℕ) : ℝ) ≤ c := by
      rw [div_le_iff₀ h2k_pos]; exact Nat.floor_le (mul_nonneg hc h2k_pos.le)
    have hhi : c ≤ ((m + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
      rw [le_div_iff₀ h2k_pos, Nat.cast_add, Nat.cast_one]
      exact (Nat.lt_floor_add_one (c * ((2 ^ k : ℕ) : ℝ))).le
    have hcf_m := ofReal_measurable_level_sets (measurable_const_mul_real c hf)
    have hlo_m :=
      ofReal_measurable_level_sets (measurable_const_mul_real ((m : ℝ) / ((2 ^ k : ℕ) : ℝ)) hf)
    have hhi_m :=
      ofReal_measurable_level_sets (measurable_const_mul_real (((m + 1 : ℕ) : ℝ) /
      ((2 ^ k : ℕ) : ℝ)) hf)
    have hdiff_r : (((m + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)) =
      (m : ℝ) / ((2 ^ k : ℕ) : ℝ) + 1 / ((2 ^ k : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one, add_div]
    constructor
    · calc nnIntegral μ (fun x => ENNReal.ofReal (c * f x))
          ≤ nnIntegral μ (fun x =>
            ENNReal.ofReal ((((m + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)) * f x)) :=
            nnIntegral_mono μ hcf_m.1 hcf_m.2 hhi_m.1 hhi_m.2 fun x =>
              ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hhi (hf_nn x))
        _ = ENNReal.ofReal (((m + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)) *
          nnIntegral μ (fun x => ENNReal.ofReal (f x)) :=
            hdyad (m + 1) k
        _ ≤ ENNReal.ofReal (c + 1 / ((2 ^ k : ℕ) : ℝ)) *
          nnIntegral μ (fun x => ENNReal.ofReal (f x)) := by
            gcongr; linarith
        _ = ENNReal.ofReal c * nnIntegral μ (fun x => ENNReal.ofReal (f x)) +
              ENNReal.ofReal (1 / ((2 ^ k : ℕ) : ℝ)) *
                nnIntegral μ (fun x => ENNReal.ofReal (f x)) := by
            rw [ENNReal.ofReal_add hc (by positivity), add_mul]
        _ ≤ ENNReal.ofReal c * nnIntegral μ (fun x => ENNReal.ofReal (f x)) + ENNReal.ofReal ε := by
            refine add_le_add_right ?_ _
            calc ENNReal.ofReal (1 / ((2 ^ k : ℕ) : ℝ)) *
              nnIntegral μ (fun x => ENNReal.ofReal (f x))
                ≤ ENNReal.ofReal (1 / ((2 ^ k : ℕ) : ℝ)) * ENNReal.ofReal M :=
                  mul_le_mul_right hf_int_le _
              _ = ENNReal.ofReal (M / ((2 ^ k : ℕ) : ℝ)) := by
                  rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
              _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hstep_lt.le
    · calc ENNReal.ofReal c * nnIntegral μ (fun x => ENNReal.ofReal (f x))
          ≤ ENNReal.ofReal ((m : ℝ) / ((2 ^ k : ℕ) : ℝ) + 1 / ((2 ^ k : ℕ) : ℝ)) *
              nnIntegral μ (fun x => ENNReal.ofReal (f x)) := by
            gcongr; linarith
        _ = ENNReal.ofReal ((m : ℝ) / ((2 ^ k : ℕ) : ℝ)) *
          nnIntegral μ (fun x => ENNReal.ofReal (f x)) +
              ENNReal.ofReal (1 / ((2 ^ k : ℕ) : ℝ)) *
                nnIntegral μ (fun x => ENNReal.ofReal (f x)) := by
            rw [ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
        _ = nnIntegral μ (fun x => ENNReal.ofReal (((m : ℝ) / ((2 ^ k : ℕ) : ℝ)) * f x)) +
              ENNReal.ofReal (1 / ((2 ^ k : ℕ) : ℝ)) *
                nnIntegral μ (fun x => ENNReal.ofReal (f x)) := by
            rw [hdyad m k]
        _ ≤ nnIntegral μ (fun x => ENNReal.ofReal (c * f x)) + ENNReal.ofReal ε := by
            refine add_le_add
              (nnIntegral_mono μ hlo_m.1 hlo_m.2 hcf_m.1 hcf_m.2 fun x =>
                ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hlo (hf_nn x))) ?_
            calc ENNReal.ofReal (1 / ((2 ^ k : ℕ) : ℝ)) *
              nnIntegral μ (fun x => ENNReal.ofReal (f x))
                ≤ ENNReal.ofReal (1 / ((2 ^ k : ℕ) : ℝ)) * ENNReal.ofReal M :=
                  mul_le_mul_right hf_int_le _
              _ = ENNReal.ofReal (M / ((2 ^ k : ℕ) : ℝ)) := by
                  rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
              _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hstep_lt.le
  apply le_antisymm
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    simpa [ENNReal.ofReal_coe_nnreal] using (happrox (ε : ℝ) (NNReal.coe_pos.mpr hε)).1
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    simpa [ENNReal.ofReal_coe_nnreal] using (happrox (ε : ℝ) (NNReal.coe_pos.mpr hε)).2


end SolveAll.QMCConfidenceIntervalsNoEnvelope

end

end Papers.qmc_ci_bounds
