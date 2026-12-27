module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Underparameterized Optimal Subsample Sizes in Infinite-Ensemble M-Estimator
Subagging",
Hexagon 2612.01042v1 (9 December 2026), https://hexagonmath.org/2612.01042v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/subagging-optimal-k-lean/tree/fbb1cfba74831159484aba0ef6ad7c68fb8976ab
-/

public import Papers.subagging_optimal_k.Part04

/-!
# Underparameterized Optimal Subsample Sizes in Infinite-Ensemble M-Estimator Subagging (Part 5)

Part 5 of 14 of the Lean 4 formalization of Hexagon `2612.01042v1`.
-/

namespace Papers.subagging_optimal_k

@[expose] public section

noncomputable section
open Filter Topology BigOperators Matrix
namespace SolveAll.SubaggingOptimalSubsampleSize

lemma polyGrowth1_gauss1E_fst (μ σ : ℝ) {F : ℝ × ℝ → ℝ} {C : ℝ} {m : ℕ}
    (hF : Continuous F) (hC : 0 ≤ C) (hb : ∀ x y, |F (x, y)| ≤ C * (1 + |x|) ^ m * (1 + |y|) ^ m) :
    PolyGrowth1 (fun y => gauss1E μ σ (fun x => F (x, y))) := by
  have hpm : PolyGrowth1 (fun x : ℝ => (1 + |x|) ^ m) :=
    polyGrowth1_pow (polyGrowth1_add (polyGrowth1_const 1) polyGrowth1_abs) m
  have hMnn : 0 ≤ gauss1E μ σ (fun x => (1 + |x|) ^ m) :=
    g1E_nonneg (polyGrowth1_shift_scale μ σ hpm) (fun _ => by positivity)
  refine ⟨continuous_gauss1E_param μ σ (F := fun p : ℝ × ℝ => F (p.2, p.1))
    (B := fun y : ℝ => C * (1 + |y|) ^ m) (m := m)
    (hF.comp (continuous_snd.prodMk continuous_fst))
    (continuous_const.mul ((continuous_const.add continuous_abs).pow m))
    (fun _ => by positivity) (fun y x => by
      have := hb x y
      linarith [show C * (1 + |x|) ^ m * (1 + |y|) ^ m =
        C * (1 + |y|) ^ m * (1 + |x|) ^ m by ring]),
    C * gauss1E μ σ (fun x => (1 + |x|) ^ m), m, mul_nonneg hC hMnn, fun y => ?_⟩
  have hfy : PolyGrowth1 (fun x => F (x, y)) :=
    ⟨hF.comp (continuous_id.prodMk continuous_const), C * (1 + |y|) ^ m, m, by positivity,
      fun x => by
        have := hb x y
        linarith [show C * (1 + |x|) ^ m * (1 + |y|) ^ m =
          C * (1 + |y|) ^ m * (1 + |x|) ^ m by ring]⟩
  have hup := g1E_mono (polyGrowth1_shift_scale μ σ hfy)
    (polyGrowth1_shift_scale μ σ (polyGrowth1_const_mul (C * (1 + |y|) ^ m) hpm))
    (fun g => by
      have := (abs_le.mp (hb (μ + σ * g) y)).2
      linarith [show C * (1 + |μ + σ * g|) ^ m * (1 + |y|) ^ m
        = C * (1 + |y|) ^ m * (1 + |μ + σ * g|) ^ m by ring])
  have hlo := g1E_mono
    (polyGrowth1_shift_scale μ σ (polyGrowth1_const_mul (-(C * (1 + |y|) ^ m)) hpm))
    (polyGrowth1_shift_scale μ σ hfy)
    (fun g => by
      have := (abs_le.mp (hb (μ + σ * g) y)).1
      linarith [show C * (1 + |μ + σ * g|) ^ m * (1 + |y|) ^ m
        = C * (1 + |y|) ^ m * (1 + |μ + σ * g|) ^ m by ring])
  have hm1 := g1E_const_mul (C * (1 + |y|) ^ m) (polyGrowth1_shift_scale μ σ hpm)
  have hm2 := g1E_const_mul (-(C * (1 + |y|) ^ m)) (polyGrowth1_shift_scale μ σ hpm)
  have habs : |gauss1E μ σ (fun x => F (x, y))|
      ≤ C * (1 + |y|) ^ m * gauss1E μ σ (fun x => (1 + |x|) ^ m) := by
    rw [abs_le]; unfold gauss1E; constructor <;> linarith
  linarith

lemma law1Swap_noise1E_noise1E : Law1Swap noise1E noise1E := by
  intro F C m hF hC hb
  have hpg1 := polyGrowth1_gauss1E_fst 0 inlierStd hF hC hb
  have hpg2 := polyGrowth1_gauss1E_fst (-outlierShift) 1 hF hC hb
  have hpg3 := polyGrowth1_gauss1E_fst outlierShift 1 hF hC hb
  have hlhs : noise1E (fun x => noise1E (fun y => F (x, y)))
      = (3 / 4 : ℝ) * gauss1E 0 inlierStd (fun x => noise1E (fun y => F (x, y)))
        + (1 / 8 : ℝ) * gauss1E (-outlierShift) 1 (fun x => noise1E (fun y => F (x, y)))
        + (1 / 8 : ℝ) * gauss1E outlierShift 1 (fun x => noise1E (fun y => F (x, y))) := rfl
  have hrhs : noise1E (fun y => noise1E (fun x => F (x, y)))
      = noise1E (fun y => (3 / 4 : ℝ) * gauss1E 0 inlierStd (fun x => F (x, y))
        + (1 / 8 : ℝ) * gauss1E (-outlierShift) 1 (fun x => F (x, y))
        + (1 / 8 : ℝ) * gauss1E outlierShift 1 (fun x => F (x, y))) := rfl
  rw [hlhs, hrhs,
    law1Swap_gauss1E_noise1E 0 inlierStd hF hC hb,
    law1Swap_gauss1E_noise1E (-outlierShift) 1 hF hC hb,
    law1Swap_gauss1E_noise1E outlierShift 1 hF hC hb,
    noise1E_add (polyGrowth1_add (polyGrowth1_const_mul _ hpg1) (polyGrowth1_const_mul _ hpg2))
      (polyGrowth1_const_mul _ hpg3),
    noise1E_add (polyGrowth1_const_mul _ hpg1) (polyGrowth1_const_mul _ hpg2),
    noise1E_const_mul _ hpg1, noise1E_const_mul _ hpg2, noise1E_const_mul _ hpg3]

/-! ### Separable Polynomial Growth & Multi-D Product Expectations `piE` -/

lemma one_le_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has]
    have ha : 1 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs : 1 ≤ ∏ i ∈ s, f i := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    nlinarith

lemma single_le_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) {i : ι} (hi : i ∈ s) : f i ≤ ∏ j ∈ s, f j := by
  classical
  rw [← Finset.mul_prod_erase s f hi]
  have hrest : 1 ≤ ∏ j ∈ s.erase i, f j :=
    one_le_finset_prod (s.erase i) f (fun j hj => hf j (Finset.mem_of_mem_erase hj))
  have hfi : 0 ≤ f i := le_trans zero_le_one (hf i hi)
  nlinarith

lemma continuous_fin_cons {α β : Type} [TopologicalSpace α] [TopologicalSpace β] {d : ℕ}
    {f : α → β} {g : α → Fin d → β} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun a => Fin.cons (α := fun _ => β) (f a) (g a)) := by
  refine continuous_pi fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using hf
  · exact (continuous_apply j).comp hg

/-- Separable polynomial weight `∏ i : Fin d, (1 + |x i|) ^ m`. -/
def prodPoly {d : ℕ} (m : ℕ) (x : Fin d → ℝ) : ℝ :=
  ∏ i : Fin d, (1 + |x i|) ^ m

lemma continuous_prodPoly {d : ℕ} (m : ℕ) : Continuous (prodPoly (d := d) m) := by
  unfold prodPoly
  refine continuous_finsetProd _ fun i _ => ?_
  exact (continuous_const.add ((continuous_apply i).abs)).pow m

lemma one_le_prodPoly {d : ℕ} (m : ℕ) (x : Fin d → ℝ) : 1 ≤ prodPoly m x :=
  one_le_finset_prod Finset.univ _ fun i _ => one_le_pow₀ (by linarith [abs_nonneg (x i)])

lemma prodPoly_nonneg {d : ℕ} (m : ℕ) (x : Fin d → ℝ) : 0 ≤ prodPoly m x :=
  le_trans zero_le_one (one_le_prodPoly m x)

lemma prodPoly_zero {d : ℕ} (x : Fin d → ℝ) : prodPoly 0 x = 1 := by
  simp [prodPoly]

lemma prodPoly_add {d : ℕ} (m₁ m₂ : ℕ) (x : Fin d → ℝ) :
    prodPoly (m₁ + m₂) x = prodPoly m₁ x * prodPoly m₂ x := by
  simp only [prodPoly, pow_add, Finset.prod_mul_distrib]

lemma prodPoly_pow {d : ℕ} (m k : ℕ) (x : Fin d → ℝ) :
    (prodPoly m x) ^ k = prodPoly (m * k) x := by
  simp only [prodPoly, ← Finset.prod_pow, ← pow_mul]

lemma prodPoly_mono {d : ℕ} {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (x : Fin d → ℝ) :
    prodPoly m₁ x ≤ prodPoly m₂ x := by
  unfold prodPoly
  refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
  exact pow_le_pow_right₀ (by linarith [abs_nonneg (x i)]) h

lemma prodPoly_cons {d : ℕ} (m : ℕ) (a : ℝ) (v : Fin d → ℝ) :
    prodPoly m (Fin.cons a v) = (1 + |a|) ^ m * prodPoly m v := by
  unfold prodPoly
  rw [Fin.prod_univ_succ]
  simp

lemma one_add_sum_abs_le_prodPoly_one {d : ℕ} (x : Fin d → ℝ) :
    1 + ∑ i : Fin d, |x i| ≤ prodPoly 1 x := by
  unfold prodPoly
  simp only [pow_one]
  suffices ∀ s : Finset (Fin d), 1 + ∑ i ∈ s, |x i| ≤ ∏ i ∈ s, (1 + |x i|) from this Finset.univ
  intro s
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    rw [Finset.sum_cons, Finset.prod_cons]
    have hnn : 0 ≤ ∑ i ∈ s, |x i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have ha : 0 ≤ |x a| := abs_nonneg _
    have h1 : 1 + (|x a| + ∑ i ∈ s, |x i|) ≤ (1 + |x a|) * (1 + ∑ i ∈ s, |x i|) := by nlinarith
    exact le_trans h1 (mul_le_mul_of_nonneg_left ih (by linarith))

lemma abs_apply_le_prodPoly_one {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    |x i| ≤ prodPoly 1 x := by
  have h1 : |x i| ≤ ∑ j : Fin d, |x j| :=
    Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i)
  linarith [one_add_sum_abs_le_prodPoly_one x]

lemma sqNorm_le_prodPoly_two {d : ℕ} (x : Fin d → ℝ) : sqNorm x ≤ prodPoly 2 x := by
  have h1 : sqNorm x ≤ (∑ i : Fin d, |x i|) ^ 2 := by
    have hle : ∀ i : Fin d, (x i) ^ 2 ≤ |x i| * ∑ j : Fin d, |x j| := fun i => by
      have hi : |x i| ≤ ∑ j : Fin d, |x j| :=
        Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i)
      rw [← sq_abs, sq]
      exact mul_le_mul_of_nonneg_left hi (abs_nonneg _)
    calc
      sqNorm x = ∑ i : Fin d, (x i) ^ 2 := rfl
      _ ≤ ∑ i : Fin d, |x i| * ∑ j : Fin d, |x j| := Finset.sum_le_sum fun i _ => hle i
      _ = (∑ i : Fin d, |x i|) ^ 2 := by rw [← Finset.sum_mul, sq]
  have h2 : ∑ i : Fin d, |x i| ≤ prodPoly 1 x := by linarith [one_add_sum_abs_le_prodPoly_one x]
  have h3 : (∑ i : Fin d, |x i|) ^ 2 ≤ (prodPoly 1 x) ^ 2 := by
    have hnn : 0 ≤ ∑ i : Fin d, |x i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    nlinarith
  rw [prodPoly_pow] at h3
  exact le_trans h1 h3

lemma abs_dot_le_prodPoly {d : ℕ} (u v : Fin d → ℝ) :
    |dot u v| ≤ prodPoly 1 u * prodPoly 1 v := by
  calc
    |dot u v| ≤ ∑ i : Fin d, |u i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin d, |u i| * |v i| := by simp [abs_mul]
    _ ≤ ∑ i : Fin d, |u i| * prodPoly 1 v :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (abs_apply_le_prodPoly_one v i) (abs_nonneg _)
    _ = (∑ i : Fin d, |u i|) * prodPoly 1 v := by rw [← Finset.sum_mul]
    _ ≤ prodPoly 1 u * prodPoly 1 v :=
          mul_le_mul_of_nonneg_right (by
            linarith [one_add_sum_abs_le_prodPoly_one u]) (prodPoly_nonneg 1 v)

lemma prodPoly_perm {d : ℕ} (m : ℕ) (σ : Equiv.Perm (Fin d)) (x : Fin d → ℝ) :
    prodPoly m (x ∘ σ) = prodPoly m x := by
  unfold prodPoly
  exact Equiv.prod_comp σ (fun i => (1 + |x i|) ^ m)

lemma prodPoly_smul_le {d : ℕ} (m : ℕ) (c : ℝ) (x : Fin d → ℝ) :
    prodPoly m (c • x) ≤ ((1 + |c|) ^ m) ^ d * prodPoly m x := by
  unfold prodPoly
  have hfac : ∀ i : Fin d, (1 + |c * x i|) ^ m ≤ (1 + |c|) ^ m * (1 + |x i|) ^ m := fun i => by
    have h1 : 1 + |c * x i| ≤ (1 + |c|) * (1 + |x i|) := by
      rw [abs_mul]; nlinarith [abs_nonneg c, abs_nonneg (x i)]
    calc
      (1 + |c * x i|) ^ m ≤ ((1 + |c|) * (1 + |x i|)) ^ m :=
        pow_le_pow_left₀ (by linarith [abs_nonneg (c * x i)]) h1 m
      _ = (1 + |c|) ^ m * (1 + |x i|) ^ m := mul_pow _ _ m
  calc
    ∏ i : Fin d, (1 + |(c • x) i|) ^ m
        ≤ ∏ i : Fin d, ((1 + |c|) ^ m * (1 + |x i|) ^ m) :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => hfac i)
    _ = (∏ _i : Fin d, (1 + |c|) ^ m) * ∏ i : Fin d, (1 + |x i|) ^ m := Finset.prod_mul_distrib
    _ = ((1 + |c|) ^ m) ^ d * ∏ i : Fin d, (1 + |x i|) ^ m := by simp

lemma prodPoly_neg {d : ℕ} (m : ℕ) (x : Fin d → ℝ) : prodPoly m (-x) = prodPoly m x := by
  simp [prodPoly]

/-- Separable polynomial growth predicate on `Fin d → ℝ`. -/
def PolyGrowth (d : ℕ) (f : (Fin d → ℝ) → ℝ) : Prop :=
  Continuous f ∧ ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ x : Fin d → ℝ, |f x| ≤ C * prodPoly m x

lemma polyGrowth_const {d : ℕ} (c : ℝ) : PolyGrowth d (fun _ => c) :=
  ⟨continuous_const, |c|, 0, abs_nonneg c, fun x => by simp [prodPoly_zero]⟩

lemma polyGrowth_add {d : ℕ} {f g : (Fin d → ℝ) → ℝ} (hf : PolyGrowth d f) (hg : PolyGrowth d g) :
    PolyGrowth d (fun x => f x + g x) := by
  rcases hf with ⟨hfc, Cf, mf, hCf, hbf⟩
  rcases hg with ⟨hgc, Cg, mg, hCg, hbg⟩
  refine ⟨hfc.add hgc, Cf + Cg, max mf mg, add_nonneg hCf hCg, fun x => ?_⟩
  have h1 := prodPoly_mono (le_max_left mf mg) x
  have h2 := prodPoly_mono (le_max_right mf mg) x
  calc
    |f x + g x| ≤ |f x| + |g x| := abs_add_le _ _
    _ ≤ Cf * prodPoly mf x + Cg * prodPoly mg x := add_le_add (hbf x) (hbg x)
    _ ≤ Cf * prodPoly (max mf mg) x + Cg * prodPoly (max mf mg) x :=
          add_le_add (mul_le_mul_of_nonneg_left h1 hCf) (mul_le_mul_of_nonneg_left h2 hCg)
    _ = (Cf + Cg) * prodPoly (max mf mg) x := by ring

lemma polyGrowth_mul {d : ℕ} {f g : (Fin d → ℝ) → ℝ} (hf : PolyGrowth d f) (hg : PolyGrowth d g) :
    PolyGrowth d (fun x => f x * g x) := by
  rcases hf with ⟨hfc, Cf, mf, hCf, hbf⟩
  rcases hg with ⟨hgc, Cg, mg, hCg, hbg⟩
  refine ⟨hfc.mul hgc, Cf * Cg, mf + mg, mul_nonneg hCf hCg, fun x => ?_⟩
  rw [abs_mul, prodPoly_add]
  have := mul_le_mul (hbf x) (hbg x) (abs_nonneg _) (mul_nonneg hCf (prodPoly_nonneg mf x))
  linarith [show Cf * prodPoly mf x * (Cg * prodPoly mg x) =
    Cf * Cg * (prodPoly mf x * prodPoly mg x) by ring]

lemma polyGrowth_const_mul {d : ℕ} (c : ℝ) {f : (Fin d → ℝ) → ℝ} (hf : PolyGrowth d f) :
    PolyGrowth d (fun x => c * f x) :=
  polyGrowth_mul (polyGrowth_const c) hf

lemma polyGrowth_sub {d : ℕ} {f g : (Fin d → ℝ) → ℝ} (hf : PolyGrowth d f) (hg : PolyGrowth d g) :
    PolyGrowth d (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using polyGrowth_add hf (polyGrowth_const_mul (-1) hg)

lemma polyGrowth_pow {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : PolyGrowth d f) (k : ℕ) :
    PolyGrowth d (fun x => (f x) ^ k) := by
  induction k with
  | zero => simpa using polyGrowth_const 1
  | succ k ih => simpa [pow_succ] using polyGrowth_mul ih hf

lemma polyGrowth_finset_sum {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → (Fin d → ℝ) → ℝ)
    (hf : ∀ i ∈ s, PolyGrowth d (f i)) :
    PolyGrowth d (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using polyGrowth_const 0
  | insert a s has ih =>
    have ha := hf a (Finset.mem_insert_self a s)
    have hs := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = (fun x => f a x + ∑ i ∈ s, f i x) := by
      ext x; exact Finset.sum_insert has
    rw [heq]; exact polyGrowth_add ha hs

lemma polyGrowth_comp_smul {d : ℕ} (c : ℝ) {f : (Fin d → ℝ) → ℝ} (hf : PolyGrowth d f) :
    PolyGrowth d (fun x => f (c • x)) := by
  rcases hf with ⟨hfc, C, m, hC, hbf⟩
  refine ⟨hfc.comp (continuous_const_smul c), C * ((1 + |c|) ^ m) ^ d, m, by positivity,
    fun x => ?_⟩
  calc
    |f (c • x)| ≤ C * prodPoly m (c • x) := hbf (c • x)
    _ ≤ C * (((1 + |c|) ^ m) ^ d * prodPoly m x) :=
      mul_le_mul_of_nonneg_left (prodPoly_smul_le m c x) hC
    _ = C * ((1 + |c|) ^ m) ^ d * prodPoly m x := by ring

lemma polyGrowth_comp_perm {d : ℕ} (σ : Equiv.Perm (Fin d)) {f : (Fin d → ℝ) →
  ℝ} (hf : PolyGrowth d f) :
    PolyGrowth d (fun x => f (x ∘ σ)) := by
  rcases hf with ⟨hfc, C, m, hC, hbf⟩
  refine ⟨hfc.comp (continuous_pi fun i => continuous_apply (σ i)), C, m, hC, fun x => ?_⟩
  simpa [prodPoly_perm] using hbf (x ∘ σ)

lemma polyGrowth_comp_neg {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : PolyGrowth d f) :
    PolyGrowth d (fun x => f (-x)) := by
  rcases hf with ⟨hfc, C, m, hC, hbf⟩
  refine ⟨hfc.comp continuous_neg, C, m, hC, fun x => ?_⟩
  simpa [prodPoly_neg] using hbf (-x)

/-- Exact product expectation over `Fin d → ℝ` induced by a 1D law `E1`. -/
def piE (E1 : (ℝ → ℝ) → ℝ) : ∀ d : ℕ, ((Fin d → ℝ) → ℝ) → ℝ
  | 0, f => f Fin.elim0
  | d + 1, f => E1 (fun x => piE E1 d (fun v => f (Fin.cons x v)))

lemma continuous_piE_param {α : Type} [TopologicalSpace α] {E1 : (ℝ → ℝ) → ℝ} (hE : IsLaw1 E1) :
    ∀ {d : ℕ} {F : α × (Fin d → ℝ) → ℝ} {B : α → ℝ} {m : ℕ},
      Continuous F → Continuous B → (∀ a, 0 ≤ B a) →
      (∀ a v, |F (a, v)| ≤ B a * prodPoly m v) →
      Continuous (fun a : α => piE E1 d (fun v => F (a, v))) ∧
        ∀ a, |piE E1 d (fun v => F (a, v))| ≤ (E1 (fun t => (1 + |t|) ^ m)) ^ d * B a
  | 0, F, B, m, hF, _, _, hbd => by
    refine ⟨hF.comp (continuous_id.prodMk continuous_const), fun a => ?_⟩
    simpa [piE, prodPoly] using hbd a Fin.elim0
  | d + 1, F, B, m, hF, hB, hB0, hbd => by
    have hcons :
      Continuous (fun p : (α × ℝ) × (Fin d → ℝ) => (p.1.1, Fin.cons (α := fun _ => ℝ) p.1.2 p.2)) :=
      (continuous_fst.comp continuous_fst).prodMk
        (continuous_fin_cons (f := fun p : (α × ℝ) × (Fin d → ℝ) => p.1.2)
          (g := fun p => p.2) (continuous_snd.comp continuous_fst) continuous_snd)
    have hG_cont : Continuous (fun p : (α × ℝ) × (Fin d → ℝ) => F (p.1.1, Fin.cons p.1.2 p.2)) :=
      hF.comp hcons
    let B' : α × ℝ → ℝ := fun p => B p.1 * (1 + |p.2|) ^ m
    have hB'_cont : Continuous B' :=
      (hB.comp continuous_fst).mul
        ((continuous_const.add (continuous_abs.comp continuous_snd)).pow m)
    have hB'_0 : ∀ p, 0 ≤ B' p := fun p => mul_nonneg (hB0 p.1) (by positivity)
    have hG_bd : ∀ p v, |F (p.1, Fin.cons p.2 v)| ≤ B' p * prodPoly m v := fun p v => by
      have := hbd p.1 (Fin.cons p.2 v)
      rw [prodPoly_cons] at this
      dsimp [B']; linarith
    obtain ⟨hH_cont, hH_bd⟩ := continuous_piE_param hE hG_cont hB'_cont hB'_0 hG_bd
    have hM1_nn : 0 ≤ E1 (fun t => (1 + |t|) ^ m) :=
      hE.nonneg (polyGrowth1_pow (polyGrowth1_add (polyGrowth1_const 1) polyGrowth1_abs) m)
        (fun _ => by positivity)
    have hH_bd' : ∀ a x, |piE E1 d (fun v => F (a, Fin.cons x v))|
        ≤ ((E1 (fun t => (1 + |t|) ^ m)) ^ d * B a) * (1 + |x|) ^ m := fun a x => by
      have := hH_bd (a, x)
      dsimp [B'] at this; linarith
    refine ⟨hE.cont_param hH_cont (continuous_const.mul hB)
      (fun a => mul_nonneg (pow_nonneg hM1_nn d) (hB0 a)) hH_bd', fun a => ?_⟩
    have hpg : PolyGrowth1 (fun x => piE E1 d (fun v => F (a, Fin.cons x v))) :=
      ⟨hH_cont.comp (continuous_const.prodMk continuous_id),
        (E1 (fun t => (1 + |t|) ^ m)) ^ d * B a, m, mul_nonneg (pow_nonneg hM1_nn d) (hB0 a),
        fun x => hH_bd' a x⟩
    have habs := hE.abs_eval_le hpg (mul_nonneg (pow_nonneg hM1_nn d) (hB0 a)) (fun x => hH_bd' a x)
    simp only [piE]
    calc
      |E1 (fun x => piE E1 d (fun v => F (a, Fin.cons x v)))|
          ≤ (E1 (fun t => (1 + |t|) ^ m)) ^ d * B a * E1 (fun t => (1 + |t|) ^ m) := habs
      _ = (E1 (fun t => (1 + |t|) ^ m)) ^ (d + 1) * B a := by rw [pow_succ]; ring

lemma polyGrowth1_piE_cons {E1 : (ℝ → ℝ) → ℝ} (hE : IsLaw1 E1) {d : ℕ}
    {f : (Fin (d + 1) → ℝ) → ℝ} (hf : PolyGrowth (d + 1) f) :
    PolyGrowth1 (fun x => piE E1 d (fun v => f (Fin.cons x v))) := by
  rcases hf with ⟨hfc, C, m, hC, hbd⟩
  have hF : Continuous (fun p : ℝ × (Fin d → ℝ) => f (Fin.cons p.1 p.2)) :=
    hfc.comp (continuous_fin_cons continuous_fst continuous_snd)
  have hB : Continuous (fun x : ℝ => C * (1 + |x|) ^ m) :=
    continuous_const.mul ((continuous_const.add continuous_abs).pow m)
  obtain ⟨hc, hbound⟩ := continuous_piE_param hE hF hB (fun _ => by positivity) fun x v => by
    have := hbd (Fin.cons x v); rw [prodPoly_cons] at this; linarith
  have hM1_nn : 0 ≤ E1 (fun t => (1 + |t|) ^ m) :=
    hE.nonneg (polyGrowth1_pow (polyGrowth1_add (polyGrowth1_const 1) polyGrowth1_abs) m)
      (fun _ => by positivity)
  refine ⟨hc, (E1 (fun t => (1 + |t|) ^ m)) ^ d * C, m, by positivity, fun x => ?_⟩
  have := hbound x; linarith

lemma polyGrowth_cons_slice {d : ℕ} {f : (Fin (d + 1) → ℝ) →
  ℝ} (hf : PolyGrowth (d + 1) f) (x : ℝ) :
    PolyGrowth d (fun v => f (Fin.cons x v)) := by
  rcases hf with ⟨hfc, C, m, hC, hbd⟩
  refine ⟨hfc.comp (continuous_fin_cons continuous_const continuous_id),
    C * (1 + |x|) ^ m, m, by positivity, fun v => ?_⟩
  have := hbd (Fin.cons x v); rw [prodPoly_cons] at this; linarith

lemma piE_const {E1 : (ℝ → ℝ) → ℝ} (hE : IsLaw1 E1) :
    ∀ (d : ℕ) (c : ℝ), piE E1 d (fun _ => c) = c
  | 0, c => rfl
  | d + 1, c => by
    simp only [piE, piE_const hE d c, hE.const_eq]

lemma piE_add {E1 : (ℝ → ℝ) → ℝ} (hE : IsLaw1 E1) :
    ∀ {d : ℕ} {f g : (Fin d → ℝ) → ℝ}, PolyGrowth d f → PolyGrowth d g →
      piE E1 d (fun x => f x + g x) = piE E1 d f + piE E1 d g
  | 0, _, _, _, _ => rfl
  | d + 1, f, g, hf, hg => by
    simp only [piE]
    have hinner : (fun x => piE E1 d (fun v => f (Fin.cons x v) + g (Fin.cons x v)))
        = (fun x => piE E1 d (fun v => f (Fin.cons x v)) + piE E1 d (fun v => g (Fin.cons x v))) :=
          by
      ext x; exact piE_add hE (polyGrowth_cons_slice hf x) (polyGrowth_cons_slice hg x)
    rw [hinner, hE.add_eq (polyGrowth1_piE_cons hE hf) (polyGrowth1_piE_cons hE hg)]

lemma piE_const_mul {E1 : (ℝ → ℝ) → ℝ} (hE : IsLaw1 E1) :
    ∀ {d : ℕ} (c : ℝ) {f : (Fin d → ℝ) → ℝ}, PolyGrowth d f →
      piE E1 d (fun x => c * f x) = c * piE E1 d f
  | 0, _, _, _ => rfl
  | d + 1, c, f, hf => by
    simp only [piE]
    have hinner : (fun x => piE E1 d (fun v => c * f (Fin.cons x v)))
        = (fun x => c * piE E1 d (fun v => f (Fin.cons x v))) := by
      ext x; exact piE_const_mul hE c (polyGrowth_cons_slice hf x)
    rw [hinner, hE.const_mul_eq c (polyGrowth1_piE_cons hE hf)]

lemma piE_sub {E1 : (ℝ → ℝ) → ℝ} (hE : IsLaw1 E1) {d : ℕ} {f g : (Fin d → ℝ) → ℝ}
    (hf : PolyGrowth d f) (hg : PolyGrowth d g) :
    piE E1 d (fun x => f x - g x) = piE E1 d f - piE E1 d g := by
  have h := piE_add hE hf (polyGrowth_const_mul (-1) hg)
  rw [piE_const_mul hE (-1) hg] at h
  have heq : (fun x => f x - g x) = (fun x => f x + (-1) * g x) := by ext x; ring
  rw [heq, h]; ring

lemma piE_finset_sum {E1 : (ℝ → ℝ) → ℝ} (hE : IsLaw1 E1) {d : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → (Fin d → ℝ) → ℝ) (hf : ∀ i ∈ s, PolyGrowth d (f i)) :
    piE E1 d (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, piE E1 d (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [piE_const hE]
  | insert a s has ih =>
    have ha := hf a (Finset.mem_insert_self a s)
    have hs := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = (fun x => f a x + ∑ i ∈ s, f i x) := by
      ext x; exact Finset.sum_insert has
    rw [heq, piE_add hE ha (polyGrowth_finset_sum s f hs), ih hs, Finset.sum_insert has]

lemma piE_mono {E1 : (ℝ → ℝ) → ℝ} (hE : IsLaw1 E1) :
    ∀ {d : ℕ} {f g : (Fin d → ℝ) → ℝ}, PolyGrowth d f → PolyGrowth d g →
      (∀ x, f x ≤ g x) → piE E1 d f ≤ piE E1 d g
  | 0, _, _, _, _, hle => hle Fin.elim0
  | d + 1, f, g, hf, hg, hle => by
    simp only [piE]
    refine hE.mono_le (polyGrowth1_piE_cons hE hf) (polyGrowth1_piE_cons hE hg) fun x => ?_
    exact piE_mono hE (polyGrowth_cons_slice hf x) (polyGrowth_cons_slice hg x) (fun v =>
      hle (Fin.cons x v))

lemma piE_nonneg {E1 : (ℝ → ℝ) → ℝ} (hE : IsLaw1 E1) {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : PolyGrowth d f) (hnn : ∀ x, 0 ≤ f x) : 0 ≤ piE E1 d f := by
  simpa [piE_const hE] using piE_mono hE (polyGrowth_const 0) hf hnn

lemma piE_cauchy_schwarz {E1 : (ℝ → ℝ) → ℝ} (hE : IsLaw1 E1) {d : ℕ} {f g : (Fin d → ℝ) → ℝ}
    (hf : PolyGrowth d f) (hg : PolyGrowth d g) :
    (piE E1 d (fun x => f x * g x)) ^ 2 ≤
      piE E1 d (fun x => (f x) ^ 2) * piE E1 d (fun x => (g x) ^ 2) := by
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * piE E1 d (fun x => (f x) ^ 2)
      - 2 * t * piE E1 d (fun x => f x * g x) + piE E1 d (fun x => (g x) ^ 2) := by
    intro t
    have hnn := piE_nonneg hE (polyGrowth_pow (polyGrowth_sub (polyGrowth_const_mul t hf) hg) 2)
      (fun x => sq_nonneg _)
    have hexp : (fun x => (t * f x - g x) ^ 2)
        = (fun x => t ^ 2 * (f x) ^ 2 - 2 * t * (f x * g x) + (g x) ^ 2) := by ext x; ring
    rw [hexp,
      piE_add hE (polyGrowth_sub (polyGrowth_const_mul (t ^ 2) (polyGrowth_pow hf 2))
        (polyGrowth_const_mul (2 * t) (polyGrowth_mul hf hg))) (polyGrowth_pow hg 2),
      piE_sub hE (polyGrowth_const_mul (t ^ 2) (polyGrowth_pow hf 2))
        (polyGrowth_const_mul (2 * t) (polyGrowth_mul hf hg)),
      piE_const_mul hE _ (polyGrowth_pow hf 2),
      piE_const_mul hE _ (polyGrowth_mul hf hg)] at hnn
    exact hnn
  set A := piE E1 d (fun x => (f x) ^ 2)
  set B := piE E1 d (fun x => f x * g x)
  set C := piE E1 d (fun x => (g x) ^ 2)
  have hA0 : 0 ≤ A := piE_nonneg hE (polyGrowth_pow hf 2) (fun _ => sq_nonneg _)
  by_cases hA : A = 0
  · have hlin : ∀ t : ℝ, 0 ≤ -2 * t * B + C := fun t => by
      have := hquad t; rw [hA, mul_zero, zero_sub] at this; linarith
    have hB0 : B = 0 := by
      by_contra hne
      have := hlin ((C + 1) / (2 * B))
      have hcalc : -2 * ((C + 1) / (2 * B)) * B = -(C + 1) := by field_simp [hne]
      linarith
    rw [hB0, hA]; norm_num
  · have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA)
    have ht := hquad (B / A)
    have hcalc : (B / A) ^ 2 * A - 2 * (B / A) * B + C = (A * C - B ^ 2) / A := by
      field_simp [hApos.ne']; ring
    rw [hcalc] at ht
    have := (div_nonneg_iff.mp ht).resolve_right (fun h => by linarith [h.2])
    linarith [this.1]

/-- Product factorization of `piE`: `E[∏ i, f i (x i)] = ∏ i, E1 (f i)`. -/
lemma piE_prod {E1 : (ℝ → ℝ) → ℝ} (hE : IsLaw1 E1) :
    ∀ {d : ℕ} (f : Fin d → ℝ → ℝ), (∀ i, PolyGrowth1 (f i)) →
      piE E1 d (fun x => ∏ i : Fin d, f i (x i)) = ∏ i : Fin d, E1 (f i)
  | 0, _, _ => by simp [piE]
  | d + 1, f, hf => by
    simp only [piE]
    have hprod_pg : PolyGrowth d (fun v => ∏ j : Fin d, f j.succ (v j)) := by
      have hC : ∀ j : Fin d, ∃ C m, 0 ≤ C ∧ ∀ t, |f j.succ t| ≤ C * (1 + |t|) ^ m := fun j =>
        (hf j.succ).2
      choose C m hC0 hbd using hC
      let M : ℕ := Finset.univ.sup m
      refine ⟨continuous_finsetProd _ fun j _ => (hf j.succ).1.comp (continuous_apply j),
        ∏ j : Fin d, C j, M, Finset.prod_nonneg (fun j _ => hC0 j), fun v => ?_⟩
      unfold prodPoly
      rw [Finset.abs_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) fun j _ => ?_
      have h1 := hbd j (v j)
      have h2 : (1 + |v j|) ^ m j ≤ (1 + |v j|) ^ M :=
        pow_le_pow_right₀ (by linarith [abs_nonneg (v j)]) (Finset.le_sup (Finset.mem_univ j))
      exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (hC0 j))
    have hinner :
      (fun x => piE E1 d (fun v => ∏ i : Fin (d + 1), f i (Fin.cons (α := fun _ => ℝ) x v i)))
        = (fun x => f 0 x * ∏ j : Fin d, E1 (f j.succ)) := by
      ext x
      have hsplit : (fun v : Fin d → ℝ => ∏ i : Fin (d + 1), f i (Fin.cons (α := fun _ => ℝ) x v i))
          = (fun v => f 0 x * ∏ j : Fin d, f j.succ (v j)) := by
        ext v; rw [Fin.prod_univ_succ]; simp
      rw [hsplit, piE_const_mul hE (f 0 x) hprod_pg,
        piE_prod hE (fun j => f j.succ) (fun j => hf j.succ)]
    rw [hinner]
    have hmul : (fun x => f 0 x * ∏ j : Fin d, E1 (f j.succ))
        = (fun x => (∏ j : Fin d, E1 (f j.succ)) * f 0 x) := by ext x; ring
    rw [hmul, hE.const_mul_eq _ (hf 0), Fin.prod_univ_succ]; ring

/-- Swapping a 1D law `E1` with a `d`-dimensional product law `piE E2 d`. -/
lemma E1_piE_swap {E1 E2 : (ℝ → ℝ) → ℝ} (hE1 : IsLaw1 E1) (hE2 : IsLaw1 E2) (hsw : Law1Swap E1 E2) :
    ∀ {d : ℕ} {F : ℝ × (Fin d → ℝ) → ℝ} {C : ℝ} {m : ℕ},
      Continuous F → 0 ≤ C →
      (∀ x v, |F (x, v)| ≤ C * (1 + |x|) ^ m * prodPoly m v) →
      E1 (fun x => piE E2 d (fun v => F (x, v))) = piE E2 d (fun v => E1 (fun x => F (x, v)))
  | 0, _, _, _, _, _, _ => rfl
  | d + 1, F, C, m, hF, hC, hbd => by
    have hcons :
      Continuous (fun p : (ℝ × ℝ) × (Fin d → ℝ) => (p.1.1, Fin.cons (α := fun _ => ℝ) p.1.2 p.2)) :=
      (continuous_fst.comp continuous_fst).prodMk
        (continuous_fin_cons (f := fun p : (ℝ × ℝ) × (Fin d → ℝ) => p.1.2)
          (g := fun p => p.2) (continuous_snd.comp continuous_fst) continuous_snd)
    let G : ℝ × ℝ → ℝ := fun p => piE E2 d (fun v => F (p.1, Fin.cons p.2 v))
    have hG_pair :=
      continuous_piE_param hE2 (F := fun p : (ℝ × ℝ) × (Fin d → ℝ) => F (p.1.1, Fin.cons p.1.2 p.2))
      (B := fun p : ℝ × ℝ => C * (1 + |p.1|) ^ m * (1 + |p.2|) ^ m) (m := m)
      (hF.comp hcons)
      ((continuous_const.mul
        ((continuous_const.add (continuous_abs.comp continuous_fst)).pow m)).mul
        ((continuous_const.add (continuous_abs.comp continuous_snd)).pow m))
      (fun _ => by positivity) fun p v => by
        have := hbd p.1 (Fin.cons p.2 v); rw [prodPoly_cons] at this; linarith
    have hM2_nn : 0 ≤ E2 (fun t => (1 + |t|) ^ m) :=
      hE2.nonneg (polyGrowth1_pow (polyGrowth1_add (polyGrowth1_const 1) polyGrowth1_abs) m)
        (fun _ => by positivity)
    have h1 : E1 (fun x => E2 (fun y => G (x, y))) = E2 (fun y => E1 (fun x => G (x, y))) :=
      hsw hG_pair.1 (mul_nonneg (pow_nonneg hM2_nn d) hC) fun x y => by
        have := hG_pair.2 (x, y); linarith
    have h2 : ∀ y : ℝ,
      E1 (fun x => G (x, y)) = piE E2 d (fun v => E1 (fun x => F (x, Fin.cons y v))) := by
      intro y
      refine E1_piE_swap hE1 hE2 hsw (F := fun p : ℝ × (Fin d → ℝ) => F (p.1, Fin.cons y p.2))
        (C := C * (1 + |y|) ^ m) (m := m)
        (hF.comp (continuous_fst.prodMk (continuous_fin_cons continuous_const continuous_snd)))
        (by positivity) fun x v => ?_
      have := hbd x (Fin.cons y v); rw [prodPoly_cons] at this; linarith
    change E1 (fun x => E2 (fun y => G (x, y))) =
      E2 (fun y => piE E2 d (fun v => E1 (fun x => F (x, Fin.cons y v))))
    rw [h1]
    congr 1; ext y; exact h2 y

/-- Full multi-D Fubini between `piE E1 d1` and `piE E2 d2`. -/
lemma piE_swap_piE {E1 E2 : (ℝ → ℝ) →
  ℝ} (hE1 : IsLaw1 E1) (hE2 : IsLaw1 E2) (hsw : Law1Swap E1 E2) :
    ∀ {d1 d2 : ℕ} {F : (Fin d1 → ℝ) × (Fin d2 → ℝ) → ℝ} {C : ℝ} {m : ℕ},
      Continuous F → 0 ≤ C →
      (∀ u v, |F (u, v)| ≤ C * prodPoly m u * prodPoly m v) →
      piE E1 d1 (fun u => piE E2 d2 (fun v => F (u, v)))
        = piE E2 d2 (fun v => piE E1 d1 (fun u => F (u, v)))
  | 0, _, _, _, _, _, _, _ => rfl
  | d1 + 1, d2, F, C, m, hF, hC, hbd => by
    change E1 (fun x => piE E1 d1 (fun u => piE E2 d2 (fun v => F (Fin.cons x u, v))))
      = piE E2 d2 (fun v => E1 (fun x => piE E1 d1 (fun u => F (Fin.cons x u, v))))
    have hstep1 : ∀ x : ℝ, piE E1 d1 (fun u => piE E2 d2 (fun v => F (Fin.cons x u, v)))
        = piE E2 d2 (fun v => piE E1 d1 (fun u => F (Fin.cons x u, v))) := by
      intro x
      refine piE_swap_piE hE1 hE2 hsw (F :=
        fun p : (Fin d1 → ℝ) × (Fin d2 → ℝ) => F (Fin.cons x p.1, p.2))
        (C := C * (1 + |x|) ^ m) (m := m)
        (hF.comp ((continuous_fin_cons continuous_const continuous_fst).prodMk continuous_snd))
        (by positivity) fun u v => ?_
      have := hbd (Fin.cons x u) v; rw [prodPoly_cons] at this; linarith
    have hrew : (fun x => piE E1 d1 (fun u => piE E2 d2 (fun v => F (Fin.cons x u, v))))
        = (fun x => piE E2 d2 (fun v => piE E1 d1 (fun u => F (Fin.cons x u, v)))) :=
      funext hstep1
    rw [hrew]
    have hcons : Continuous (fun p : (ℝ × (Fin d2 → ℝ)) × (Fin d1 → ℝ) =>
        (Fin.cons (α := fun _ => ℝ) p.1.1 p.2, p.1.2)) :=
      (continuous_fin_cons (f := fun p : (ℝ × (Fin d2 → ℝ)) × (Fin d1 → ℝ) => p.1.1)
        (g := fun p => p.2) (continuous_fst.comp continuous_fst) continuous_snd).prodMk
        (continuous_snd.comp continuous_fst)
    have hG := continuous_piE_param hE1
      (F := fun p : (ℝ × (Fin d2 → ℝ)) × (Fin d1 → ℝ) => F (Fin.cons p.1.1 p.2, p.1.2))
      (B := fun p : ℝ × (Fin d2 → ℝ) => C * (1 + |p.1|) ^ m * prodPoly m p.2) (m := m)
      (hF.comp hcons)
      ((continuous_const.mul
        ((continuous_const.add (continuous_abs.comp continuous_fst)).pow m)).mul
        ((continuous_prodPoly m).comp continuous_snd))
      (fun p => mul_nonneg (mul_nonneg hC (by positivity)) (prodPoly_nonneg m p.2)) fun p u => by
        have := hbd (Fin.cons p.1 u) p.2; rw [prodPoly_cons] at this; linarith
    have hM1_nn : 0 ≤ E1 (fun t => (1 + |t|) ^ m) :=
      hE1.nonneg (polyGrowth1_pow (polyGrowth1_add (polyGrowth1_const 1) polyGrowth1_abs) m)
        (fun _ => by positivity)
    exact E1_piE_swap hE1 hE2 hsw hG.1 (mul_nonneg (pow_nonneg hM1_nn d1) hC)
      fun x v => by have := hG.2 (x, v); linarith

/-- Swapping coordinates `0` and `1` inside `piE`. -/
lemma piE_swap_zero_one {E1 : (ℝ → ℝ) → ℝ} (hE : IsLaw1 E1) (hsw : Law1Swap E1 E1)
    {d : ℕ} {f : (Fin (d + 2) → ℝ) → ℝ} (hf : PolyGrowth (d + 2) f) :
    piE E1 (d + 2) (fun x => f (x ∘ Equiv.swap (0 : Fin (d + 2)) (1 : Fin (d + 2))))
      = piE E1 (d + 2) f := by
  rcases hf with ⟨hfc, C, m, hC, hbd⟩
  have hcons : Continuous (fun p : (ℝ × ℝ) × (Fin d → ℝ) =>
      Fin.cons (α := fun _ => ℝ) p.1.1 (Fin.cons (α := fun _ => ℝ) p.1.2 p.2)) :=
    continuous_fin_cons (f := fun p : (ℝ × ℝ) × (Fin d → ℝ) => p.1.1)
      (g := fun p => Fin.cons (α := fun _ => ℝ) p.1.2 p.2)
      (continuous_fst.comp continuous_fst)
      (continuous_fin_cons (f := fun p : (ℝ × ℝ) × (Fin d → ℝ) => p.1.2)
        (g := fun p => p.2) (continuous_snd.comp continuous_fst) continuous_snd)
  have hG := continuous_piE_param hE
    (F := fun p : (ℝ × ℝ) × (Fin d → ℝ) => f (Fin.cons p.1.1 (Fin.cons p.1.2 p.2)))
    (B := fun p : ℝ × ℝ => C * (1 + |p.1|) ^ m * (1 + |p.2|) ^ m) (m := m)
    (hfc.comp hcons)
    ((continuous_const.mul ((continuous_const.add (continuous_abs.comp continuous_fst)).pow m)).mul
      ((continuous_const.add (continuous_abs.comp continuous_snd)).pow m))
    (fun _ => by positivity) fun p v => by
      have := hbd (Fin.cons p.1 (Fin.cons p.2 v))
      rw [prodPoly_cons, prodPoly_cons] at this; linarith
  have hM1_nn : 0 ≤ E1 (fun t => (1 + |t|) ^ m) :=
    hE.nonneg (polyGrowth1_pow (polyGrowth1_add (polyGrowth1_const 1) polyGrowth1_abs) m)
      (fun _ => by positivity)
  have hswap01 : ∀ x₀ x₁ : ℝ, ∀ v : Fin d → ℝ,
      (Fin.cons x₀ (Fin.cons x₁ v)) ∘ Equiv.swap (0 : Fin (d + 2)) (1 : Fin (d + 2))
        = Fin.cons x₁ (Fin.cons x₀ v) := by
    intro x₀ x₁ v
    ext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · simp [Equiv.swap_apply_left]
    · simp [Equiv.swap_apply_right]
    · have hne0 : k.succ.succ ≠ (0 : Fin (d + 2)) := Fin.succ_ne_zero _
      have hne1 : k.succ.succ ≠ (1 : Fin (d + 2)) := by
        intro h; have := congrArg Fin.val h; simp at this
      simp [Function.comp, Equiv.swap_apply_of_ne_of_ne hne0 hne1]
  change E1 (fun x₀ => E1 (fun x₁ => piE E1 d (fun v =>
      f ((Fin.cons x₀ (Fin.cons x₁ v)) ∘ Equiv.swap (0 : Fin (d + 2)) (1 : Fin (d + 2))))))
    = E1 (fun x₀ => E1 (fun x₁ => piE E1 d (fun v => f (Fin.cons x₀ (Fin.cons x₁ v)))))
  have hrew : (fun x₀ => E1 (fun x₁ => piE E1 d (fun v =>
        f ((Fin.cons x₀ (Fin.cons x₁ v)) ∘ Equiv.swap (0 : Fin (d + 2)) (1 : Fin (d + 2))))))
      = (fun x₀ => E1 (fun x₁ => piE E1 d (fun v => f (Fin.cons x₁ (Fin.cons x₀ v))))) := by
    ext x₀; congr 1; ext x₁; congr 1; ext v; rw [hswap01]
  rw [hrew]
  exact (hsw hG.1 (mul_nonneg (pow_nonneg hM1_nn d) hC)
    fun x y => by have := hG.2 (x, y); linarith).symm

/-- Conjugation identity `swap 0 (j+2) = swap 0 1 * swap 1 (j+2) * swap 0 1` on `Fin (d + 2)`. -/
lemma swap_zero_succ_succ_conj {d : ℕ} (j : Fin d) :
    Equiv.swap (0 : Fin (d + 2)) j.succ.succ
      = Equiv.swap (0 : Fin (d + 2)) 1 * Equiv.swap (1 : Fin (d + 2)) j.succ.succ
        * Equiv.swap (0 : Fin (d + 2)) 1 := by
  have h01 : (0 : Fin (d + 2)) ≠ 1 := fun h => by have := congrArg Fin.val h; simp at this
  have h0j : (0 : Fin (d + 2)) ≠ j.succ.succ := (Fin.succ_ne_zero _).symm
  have h1j : (1 : Fin (d + 2)) ≠ j.succ.succ := fun h => by have := congrArg Fin.val h; simp at this
  ext k
  simp only [Equiv.Perm.mul_apply]
  by_cases hk0 : k = 0
  · subst hk0
    rw [Equiv.swap_apply_left, Equiv.swap_apply_left, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne h0j.symm h1j.symm]
  · by_cases hk1 : k = 1
    · subst hk1
      rw [Equiv.swap_apply_of_ne_of_ne h01.symm h1j, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne h01 h0j, Equiv.swap_apply_left]
    · by_cases hkj : k = j.succ.succ
      · subst hkj
        rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hk0 hk1,
          Equiv.swap_apply_right, Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne hk0 hkj, Equiv.swap_apply_of_ne_of_ne hk0 hk1,
          Equiv.swap_apply_of_ne_of_ne hk1 hkj, Equiv.swap_apply_of_ne_of_ne hk0 hk1]

lemma cons_comp_swap_succ {α : Type*} {d : ℕ} (x₀ : α) (v : Fin (d + 1) → α) (i j : Fin (d + 1)) :
    (Fin.cons (α := fun _ => α) x₀ v) ∘ Equiv.swap i.succ j.succ
      = Fin.cons (α := fun _ => α) x₀ (v ∘ Equiv.swap i j) := by
  ext k
  refine Fin.cases ?_ (fun k' => ?_) k
  · simp [Function.comp,
      Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i).symm (Fin.succ_ne_zero j).symm]
  · by_cases h1 : k' = i
    · subst h1; simp [Function.comp, Equiv.swap_apply_left]
    · by_cases h2 : k' = j
      · subst h2; simp [Function.comp, Equiv.swap_apply_right]
      · have hs1 : k'.succ ≠ i.succ := fun h => h1 (Fin.succ_injective _ h)
        have hs2 : k'.succ ≠ j.succ := fun h => h2 (Fin.succ_injective _ h)
        simp [Function.comp, Equiv.swap_apply_of_ne_of_ne hs1 hs2,
          Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- Transposition invariance of `piE` for arbitrary `i j : Fin d`. -/
lemma piE_swap_fin {E1 : (ℝ → ℝ) → ℝ} (hE : IsLaw1 E1) (hsw : Law1Swap E1 E1) :
    ∀ {d : ℕ} (i j : Fin d) {f : (Fin d → ℝ) → ℝ}, PolyGrowth d f →
      piE E1 d (fun x => f (x ∘ Equiv.swap i j)) = piE E1 d f
  | 0, i, _, _, _ => Fin.elim0 i
  | 1, i, j, _, _ => by
    have hij : i = j := Subsingleton.elim i j
    subst hij; simp
  | d + 2, i, j, f, hf => by
    have hsucc : ∀ (i' j' : Fin (d + 1)) {g : (Fin (d + 2) → ℝ) → ℝ}, PolyGrowth (d + 2) g →
        piE E1 (d + 2) (fun x => g (x ∘ Equiv.swap i'.succ j'.succ)) = piE E1 (d + 2) g := by
      intro i' j' g hg
      change E1 (fun x₀ =>
        piE E1 (d + 1) (fun v => g ((Fin.cons x₀ v) ∘ Equiv.swap i'.succ j'.succ)))
        = E1 (fun x₀ => piE E1 (d + 1) (fun v => g (Fin.cons x₀ v)))
      congr 1; ext x₀
      have hrew : (fun v : Fin (d + 1) → ℝ => g ((Fin.cons x₀ v) ∘ Equiv.swap i'.succ j'.succ))
          = (fun v => g (Fin.cons x₀ (v ∘ Equiv.swap i' j'))) := by
        ext v; rw [cons_comp_swap_succ]
      rw [hrew]
      exact piE_swap_fin hE hsw i' j' (polyGrowth_cons_slice hg x₀)
    have hzero : ∀ (j' : Fin (d + 1)),
        piE E1 (d + 2) (fun x => f (x ∘ Equiv.swap (0 : Fin (d + 2)) j'.succ)) =
          piE E1 (d + 2) f := by
      intro j'
      refine Fin.cases ?_ (fun j'' => ?_) j'
      · exact piE_swap_zero_one hE hsw hf
      · have hconj := swap_zero_succ_succ_conj j''
        have hcomp : ∀ x : Fin (d + 2) → ℝ,
            x ∘ Equiv.swap (0 : Fin (d + 2)) j''.succ.succ
              = ((x ∘ Equiv.swap (0 : Fin (d + 2)) 1)
                ∘ Equiv.swap (1 : Fin (d + 2)) j''.succ.succ)
                ∘ Equiv.swap (0 : Fin (d + 2)) 1 := by
          intro x; ext k; rw [hconj]; rfl
        have hrew0 : (fun x => f (x ∘ Equiv.swap (0 : Fin (d + 2)) j''.succ.succ))
            = (fun x => f (((x ∘ Equiv.swap (0 : Fin (d + 2)) 1)
                ∘ Equiv.swap (1 : Fin (d + 2)) j''.succ.succ)
                ∘ Equiv.swap (0 : Fin (d + 2)) 1)) := by
          ext x; rw [hcomp]
        rw [hrew0]
        have hg1 := polyGrowth_comp_perm (Equiv.swap (0 : Fin (d + 2)) 1) hf
        have hg2 := polyGrowth_comp_perm (Equiv.swap (1 : Fin (d + 2)) j''.succ.succ) hg1
        have hA := piE_swap_zero_one hE hsw hg2
        have hB := hsucc (0 : Fin (d + 1)) j''.succ hg1
        have hC := piE_swap_zero_one hE hsw hf
        simpa only [Function.comp] using hA.trans (hB.trans hC)
    refine Fin.cases ?_ (fun i' => ?_) i
    · refine Fin.cases ?_ (fun j' => ?_) j
      · simp
      · exact hzero j'
    · refine Fin.cases ?_ (fun j' => ?_) j
      · rw [Equiv.swap_comm]; exact hzero i'
      · exact hsucc i' j' hf

/-- Full permutation invariance of `piE`. -/
lemma piE_perm {E1 : (ℝ → ℝ) → ℝ} (hE : IsLaw1 E1) (hsw : Law1Swap E1 E1)
    {d : ℕ} (σ : Equiv.Perm (Fin d)) {f : (Fin d → ℝ) → ℝ} (hf : PolyGrowth d f) :
    piE E1 d (fun x => f (x ∘ σ)) = piE E1 d f := by
  induction σ using Equiv.Perm.swap_induction_on generalizing f with
  | one => simp
  | swap_mul τ a b _ ih =>
    have hcomp : (fun x : Fin d → ℝ => f (x ∘ ⇑(Equiv.swap a b * τ)))
        = (fun x => f ((x ∘ ⇑(Equiv.swap a b)) ∘ ⇑τ)) := by
      ext x; congr 1
    rw [hcomp]
    have hstep1 := piE_swap_fin hE hsw a b (polyGrowth_comp_perm τ hf)
    rw [hstep1]
    exact ih hf

/-- Coordinate-wise negation invariance of `piE` for symmetric 1D laws. -/
lemma piE_neg_arg {E1 : (ℝ → ℝ) → ℝ} (hE : IsLaw1 E1)
    (hneg : ∀ {f : ℝ → ℝ}, PolyGrowth1 f → E1 (fun x => f (-x)) = E1 f) :
    ∀ {d : ℕ} {f : (Fin d → ℝ) → ℝ}, PolyGrowth d f → piE E1 d (fun x => f (-x)) = piE E1 d f
  | 0, f, _ => by
    simp only [piE]
    congr 1; ext i; exact Fin.elim0 i
  | d + 1, f, hf => by
    change E1 (fun x => piE E1 d (fun v => f (-(Fin.cons (α := fun _ => ℝ) x v))))
      = E1 (fun x => piE E1 d (fun v => f (Fin.cons (α := fun _ => ℝ) x v)))
    have hcons_neg : ∀ (x : ℝ) (v : Fin d → ℝ),
        -(Fin.cons (α := fun _ => ℝ) x v) = Fin.cons (α := fun _ => ℝ) (-x) (-v) := by
      intro x v; ext i; refine Fin.cases (by simp) (fun j => by simp) i
    have hinner : (fun x => piE E1 d (fun v => f (-(Fin.cons (α := fun _ => ℝ) x v))))
        = (fun x => piE E1 d (fun v => f (Fin.cons (α := fun _ => ℝ) (-x) v))) := by
      ext x
      have h1 : (fun v => f (-(Fin.cons (α := fun _ => ℝ) x v)))
          = (fun v => f (Fin.cons (α := fun _ => ℝ) (-x) (-v))) := by
        ext v; rw [hcons_neg]
      rw [h1]
      exact piE_neg_arg hE hneg (polyGrowth_cons_slice hf (-x))
    rw [hinner]
    exact hneg (polyGrowth1_piE_cons hE hf)

/-- Single-coordinate marginal: `piE E1 d (fun x => h (x i)) = E1 h`. -/
lemma piE_coord {E1 : (ℝ → ℝ) → ℝ} (hE : IsLaw1 E1) (hsw : Law1Swap E1 E1)
    {d : ℕ} (i : Fin d) {h : ℝ → ℝ} (hh : PolyGrowth1 h) :
    piE E1 d (fun x => h (x i)) = E1 h := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    have hpg : PolyGrowth (d + 1) (fun x : Fin (d + 1) → ℝ => h (x i)) := by
      rcases hh with ⟨hhc, C, m, hC, hbd⟩
      refine ⟨hhc.comp (continuous_apply i), C, m, hC, fun x => ?_⟩
      have h1 : (1 + |x i|) ^ m ≤ prodPoly m x := by
        unfold prodPoly
        exact single_le_finset_prod Finset.univ (fun j => (1 + |x j|) ^ m)
          (fun j _ => one_le_pow₀ (by linarith [abs_nonneg (x j)])) (Finset.mem_univ i)
      exact le_trans (hbd (x i)) (mul_le_mul_of_nonneg_left h1 hC)
    have hswap := piE_swap_fin hE hsw (0 : Fin (d + 1)) i hpg
    rw [← hswap]
    have hrew : (fun x : Fin (d + 1) → ℝ => h ((x ∘ Equiv.swap (0 : Fin (d + 1)) i) i))
        = (fun x => h (x 0)) := by
      ext x; simp [Function.comp, Equiv.swap_apply_right]
    rw [hrew]
    simp only [piE, Fin.cons_zero, piE_const hE]

/-! ### Exact Problem Distributions (`gaussStdE`, `gaussRowE`, `signalE`, `noiseE`, `designE`,
`dataE`, `expectedRisk`) -/

/-- Exact standard multivariate Gaussian expectation `E_{G ~ N(0, I_d)}[f(G)]`. -/
def gaussStdE (d : ℕ) (f : (Fin d → ℝ) → ℝ) : ℝ :=
  piE g1E d f

/-- Exact design row expectation `E_{x ~ N(0, I_p / p)}[f(x)]`. -/
def gaussRowE (p : ℕ) (f : (Fin p → ℝ) → ℝ) : ℝ :=
  gaussStdE p (fun u => f ((Real.sqrt (p : ℝ))⁻¹ • u))

/-- Exact signal expectation `E_{θ ~ N(0, rhoVal^2 I_p)}[f(θ)]`. -/
def signalE (p : ℕ) (f : (Fin p → ℝ) → ℝ) : ℝ :=
  gaussStdE p (fun u => f (rhoVal • u))

/-- Exact `n`-dimensional i.i.d. counterexample noise expectation `E_{z ~ noise1E^{\otimes
n}}[f(z)]`. -/
def noiseE (n : ℕ) (f : (Fin n → ℝ) → ℝ) : ℝ :=
  piE noise1E n f

/-- Exact design matrix expectation `E_{X_1, ..., X_n ~ i.i.d. N(0, I_p / p)}[f(X)]`. -/
def designE : ∀ (n p : ℕ), ((Fin n → Fin p → ℝ) → ℝ) → ℝ
  | 0, _, f => f Fin.elim0
  | n + 1, p, f => gaussRowE p (fun x => designE n p (fun X => f (Fin.cons x X)))

/-- Exact full data expectation `E_{X, θ, z}[f X θ z]`. -/
def dataE (n p : ℕ) (f : (Fin n → Fin p → ℝ) → (Fin p → ℝ) → (Fin n → ℝ) → ℝ) : ℝ :=
  designE n p (fun X => signalE p (fun θ => noiseE n (fun z => f X θ z)))

/-- Exact expected squared prediction risk
    `R_{n,p}(λ, k) = E[(1 / p) ‖θ̃_∞(λ, k) - θ‖_2^2]`. -/
def expectedRisk (n p : ℕ) (lam : ℝ) (k : ℕ) : ℝ :=
  dataE n p (fun X θ z => (p : ℝ)⁻¹ * sqNorm (fullEnsemble lam k X (responseVec X θ z) - θ))

/-- Matrix separable polynomial weight `∏ i : Fin n, ∏ j : Fin p, (1 + |X i j|) ^ m`. -/
def matProdPoly {n p : ℕ} (m : ℕ) (X : Fin n → Fin p → ℝ) : ℝ :=
  ∏ i : Fin n, prodPoly m (X i)

lemma continuous_matProdPoly {n p : ℕ} (m : ℕ) : Continuous (matProdPoly (n := n) (p := p) m) := by
  unfold matProdPoly
  exact continuous_finsetProd _ fun i _ => (continuous_prodPoly m).comp (continuous_apply i)

lemma one_le_matProdPoly {n p : ℕ} (m : ℕ) (X : Fin n → Fin p → ℝ) : 1 ≤ matProdPoly m X :=
  one_le_finset_prod Finset.univ _ fun i _ => one_le_prodPoly m (X i)

lemma matProdPoly_nonneg {n p : ℕ} (m : ℕ) (X : Fin n → Fin p → ℝ) : 0 ≤ matProdPoly m X :=
  le_trans zero_le_one (one_le_matProdPoly m X)

lemma matProdPoly_cons {n p : ℕ} (m : ℕ) (x : Fin p → ℝ) (X : Fin n → Fin p → ℝ) :
    matProdPoly m (Fin.cons x X) = prodPoly m x * matProdPoly m X := by
  unfold matProdPoly
  rw [Fin.prod_univ_succ]; simp

lemma matProdPoly_mono {n p : ℕ} {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (X : Fin n → Fin p → ℝ) :
    matProdPoly m₁ X ≤ matProdPoly m₂ X :=
  Finset.prod_le_prod₀ (fun i _ => prodPoly_nonneg m₁ (X i)) (fun i _ => prodPoly_mono h (X i))

lemma matProdPoly_add {n p : ℕ} (m₁ m₂ : ℕ) (X : Fin n → Fin p → ℝ) :
    matProdPoly (m₁ + m₂) X = matProdPoly m₁ X * matProdPoly m₂ X := by
  simp only [matProdPoly, prodPoly_add, Finset.prod_mul_distrib]

lemma matProdPoly_perm {n p : ℕ} (m : ℕ) (σ : Equiv.Perm (Fin n)) (X : Fin n → Fin p → ℝ) :
    matProdPoly m (X ∘ σ) = matProdPoly m X := by
  unfold matProdPoly
  exact Equiv.prod_comp σ (fun i => prodPoly m (X i))

lemma prodPoly_row_le_matProdPoly {n p : ℕ} (m : ℕ) (X : Fin n → Fin p → ℝ) (i : Fin n) :
    prodPoly m (X i) ≤ matProdPoly m X :=
  single_le_finset_prod Finset.univ (fun j => prodPoly m (X j))
    (fun j _ => one_le_prodPoly m (X j)) (Finset.mem_univ i)

/-- Matrix separable polynomial growth on `Fin n → Fin p → ℝ`. -/
def MatPolyGrowth (n p : ℕ) (f : (Fin n → Fin p → ℝ) → ℝ) : Prop :=
  Continuous f ∧ ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ X : Fin n → Fin p → ℝ, |f X| ≤ C * matProdPoly m X

lemma continuous_gaussRowE_param {α : Type} [TopologicalSpace α] {p : ℕ}
    {F : α × (Fin p → ℝ) → ℝ} {B : α → ℝ} {m : ℕ}
    (hF : Continuous F) (hB : Continuous B) (hB0 : ∀ a, 0 ≤ B a)
    (hbd : ∀ a x, |F (a, x)| ≤ B a * prodPoly m x) :
    Continuous (fun a : α => gaussRowE p (fun x => F (a, x))) ∧
      ∀ a, |gaussRowE p (fun x => F (a, x))|
        ≤ (g1E (fun t => (1 + |t|) ^ m) * (1 + |(Real.sqrt (p : ℝ))⁻¹|) ^ m) ^ p * B a := by
  unfold gaussRowE gaussStdE
  set c : ℝ := (Real.sqrt (p : ℝ))⁻¹
  have hG := continuous_piE_param isLaw1_g1E
    (F := fun q : α × (Fin p → ℝ) => F (q.1, c • q.2))
    (B := fun a => ((1 + |c|) ^ m) ^ p * B a) (m := m)
    (hF.comp (continuous_fst.prodMk (continuous_snd.const_smul c)))
    (continuous_const.mul hB) (fun a => mul_nonneg (by positivity) (hB0 a)) fun a u => by
      calc
        |F (a, c • u)| ≤ B a * prodPoly m (c • u) := hbd a (c • u)
        _ ≤ B a * (((1 + |c|) ^ m) ^ p * prodPoly m u) :=
              mul_le_mul_of_nonneg_left (prodPoly_smul_le m c u) (hB0 a)
        _ = ((1 + |c|) ^ m) ^ p * B a * prodPoly m u := by ring
  refine ⟨hG.1, fun a => ?_⟩
  have h1 := hG.2 a
  rw [mul_pow]
  linarith

lemma continuous_designE_param {α : Type} [TopologicalSpace α] {p : ℕ} :
    ∀ {n : ℕ} {F : α × (Fin n → Fin p → ℝ) → ℝ} {B : α → ℝ} {m : ℕ},
      Continuous F → Continuous B → (∀ a, 0 ≤ B a) →
      (∀ a X, |F (a, X)| ≤ B a * matProdPoly m X) →
      Continuous (fun a : α => designE n p (fun X => F (a, X))) ∧
        ∀ a, |designE n p (fun X => F (a, X))|
          ≤ ((g1E (fun t => (1 + |t|) ^ m) * (1 + |(Real.sqrt (p : ℝ))⁻¹|) ^ m) ^ p) ^ n * B a
  | 0, F, B, m, hF, _, _, hbd => by
    refine ⟨hF.comp (continuous_id.prodMk continuous_const), fun a => ?_⟩
    simpa [designE, matProdPoly] using hbd a Fin.elim0
  | n + 1, F, B, m, hF, hB, hB0, hbd => by
    have hcons : Continuous (fun q : (α × (Fin p → ℝ)) × (Fin n → Fin p → ℝ) =>
        (q.1.1, Fin.cons (α := fun _ => Fin p → ℝ) q.1.2 q.2)) :=
      (continuous_fst.comp continuous_fst).prodMk
        (continuous_fin_cons (f := fun q : (α × (Fin p → ℝ)) × (Fin n → Fin p → ℝ) => q.1.2)
          (g := fun q => q.2) (continuous_snd.comp continuous_fst) continuous_snd)
    have hG := continuous_designE_param (p := p) (n := n)
      (F := fun q : (α × (Fin p → ℝ)) × (Fin n → Fin p → ℝ) => F (q.1.1, Fin.cons q.1.2 q.2))
      (B := fun q : α × (Fin p → ℝ) => B q.1 * prodPoly m q.2) (m := m)
      (hF.comp hcons)
      ((hB.comp continuous_fst).mul ((continuous_prodPoly m).comp continuous_snd))
      (fun q => mul_nonneg (hB0 q.1) (prodPoly_nonneg m q.2)) fun q X => by
        have := hbd q.1 (Fin.cons q.2 X); rw [matProdPoly_cons] at this; linarith
    set K : ℝ := (g1E (fun t => (1 + |t|) ^ m) * (1 + |(Real.sqrt (p : ℝ))⁻¹|) ^ m) ^ p
    have hM1_nn : 0 ≤ g1E (fun t => (1 + |t|) ^ m) :=
      g1E_nonneg (polyGrowth1_pow (polyGrowth1_add (polyGrowth1_const 1) polyGrowth1_abs) m)
        (fun _ => by positivity)
    have hK_nn : 0 ≤ K := pow_nonneg (mul_nonneg hM1_nn (by positivity)) p
    have hH := continuous_gaussRowE_param (p := p)
      (F := fun q : α × (Fin p → ℝ) => designE n p (fun X => F (q.1, Fin.cons q.2 X)))
      (B := fun a => K ^ n * B a) (m := m)
      hG.1 (continuous_const.mul hB) (fun a => mul_nonneg (pow_nonneg hK_nn n) (hB0 a))
      fun a x => by have := hG.2 (a, x); linarith
    refine ⟨hH.1, fun a => ?_⟩
    simp only [designE]
    have h1 := hH.2 a
    have hpow : K * (K ^ n * B a) = K ^ (n + 1) * B a := by rw [pow_succ]; ring
    linarith

lemma gaussRowE_const (p : ℕ) (c : ℝ) : gaussRowE p (fun _ => c) = c := piE_const isLaw1_g1E p c

lemma gaussRowE_add {p : ℕ} {f g : (Fin p → ℝ) → ℝ} (hf : PolyGrowth p f) (hg : PolyGrowth p g) :
    gaussRowE p (fun x => f x + g x) = gaussRowE p f + gaussRowE p g :=
  piE_add isLaw1_g1E (polyGrowth_comp_smul _ hf) (polyGrowth_comp_smul _ hg)

lemma gaussRowE_const_mul {p : ℕ} (c : ℝ) {f : (Fin p → ℝ) → ℝ} (hf : PolyGrowth p f) :
    gaussRowE p (fun x => c * f x) = c * gaussRowE p f :=
  piE_const_mul isLaw1_g1E c (polyGrowth_comp_smul _ hf)

lemma gaussRowE_mono {p : ℕ} {f g : (Fin p → ℝ) → ℝ} (hf : PolyGrowth p f) (hg : PolyGrowth p g)
    (hle : ∀ x, f x ≤ g x) : gaussRowE p f ≤ gaussRowE p g :=
  piE_mono isLaw1_g1E (polyGrowth_comp_smul _ hf) (polyGrowth_comp_smul _ hg) (fun _ => hle _)

lemma gaussRowE_swap_piE {E2 : (ℝ → ℝ) → ℝ} (hE2 : IsLaw1 E2) (hsw : Law1Swap g1E E2)
    {p d2 : ℕ} {F : (Fin p → ℝ) × (Fin d2 → ℝ) → ℝ} {C : ℝ} {m : ℕ}
    (hF : Continuous F) (hC : 0 ≤ C)
    (hbd : ∀ x v, |F (x, v)| ≤ C * prodPoly m x * prodPoly m v) :
    gaussRowE p (fun x => piE E2 d2 (fun v => F (x, v)))
      = piE E2 d2 (fun v => gaussRowE p (fun x => F (x, v))) := by
  unfold gaussRowE gaussStdE
  set c : ℝ := (Real.sqrt (p : ℝ))⁻¹
  refine piE_swap_piE isLaw1_g1E hE2 hsw
    (F := fun q : (Fin p → ℝ) × (Fin d2 → ℝ) => F (c • q.1, q.2))
    (C := C * ((1 + |c|) ^ m) ^ p) (m := m)
    (hF.comp ((continuous_fst.const_smul c).prodMk continuous_snd))
    (by positivity) fun u v => ?_
  calc
    |F (c • u, v)| ≤ C * prodPoly m (c • u) * prodPoly m v := hbd (c • u) v
    _ ≤ C * (((1 + |c|) ^ m) ^ p * prodPoly m u) * prodPoly m v :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (prodPoly_smul_le m c u) hC)
            (prodPoly_nonneg m v)
    _ = C * ((1 + |c|) ^ m) ^ p * prodPoly m u * prodPoly m v := by ring

lemma gaussRowE_swap_gaussRowE {p : ℕ} {F : (Fin p → ℝ) × (Fin p → ℝ) → ℝ} {C : ℝ} {m : ℕ}
    (hF : Continuous F) (hC : 0 ≤ C)
    (hbd : ∀ x y, |F (x, y)| ≤ C * prodPoly m x * prodPoly m y) :
    gaussRowE p (fun x => gaussRowE p (fun y => F (x, y)))
      = gaussRowE p (fun y => gaussRowE p (fun x => F (x, y))) := by
  unfold gaussRowE gaussStdE
  set c : ℝ := (Real.sqrt (p : ℝ))⁻¹
  refine piE_swap_piE isLaw1_g1E isLaw1_g1E law1Swap_g1E_g1E
    (F := fun q : (Fin p → ℝ) × (Fin p → ℝ) => F (c • q.1, c • q.2))
    (C := C * ((1 + |c|) ^ m) ^ p * ((1 + |c|) ^ m) ^ p) (m := m)
    (hF.comp ((continuous_fst.const_smul c).prodMk (continuous_snd.const_smul c)))
    (by positivity) fun u v => ?_
  have h1 := prodPoly_smul_le m c u
  have h2 := prodPoly_smul_le m c v
  calc
    |F (c • u, c • v)| ≤ C * prodPoly m (c • u) * prodPoly m (c • v) := hbd (c • u) (c • v)
    _ ≤ C * (((1 + |c|) ^ m) ^ p * prodPoly m u) * (((1 + |c|) ^ m) ^ p * prodPoly m v) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 hC) h2 (prodPoly_nonneg m _)
            (mul_nonneg hC (mul_nonneg (by positivity) (prodPoly_nonneg m u)))
    _ = C * ((1 + |c|) ^ m) ^ p * ((1 + |c|) ^ m) ^ p * prodPoly m u * prodPoly m v := by ring

lemma polyGrowth_designE_cons {n p : ℕ} {f : (Fin (n + 1) → Fin p → ℝ) → ℝ}
    (hf : MatPolyGrowth (n + 1) p f) :
    PolyGrowth p (fun x => designE n p (fun X => f (Fin.cons x X))) := by
  rcases hf with ⟨hfc, C, m, hC, hbd⟩
  have hG := continuous_designE_param (p := p) (n := n)
    (F := fun q : (Fin p → ℝ) × (Fin n → Fin p → ℝ) => f (Fin.cons q.1 q.2))
    (B := fun x => C * prodPoly m x) (m := m)
    (hfc.comp (continuous_fin_cons continuous_fst continuous_snd))
    (continuous_const.mul (continuous_prodPoly m)) (fun x => mul_nonneg hC (prodPoly_nonneg m x))
    fun x X => by have := hbd (Fin.cons x X); rw [matProdPoly_cons] at this; linarith
  have hM1_nn : 0 ≤ g1E (fun t => (1 + |t|) ^ m) :=
    g1E_nonneg (polyGrowth1_pow (polyGrowth1_add (polyGrowth1_const 1) polyGrowth1_abs) m)
      (fun _ => by positivity)
  have hK_nn : 0 ≤ ((g1E (fun t => (1 + |t|) ^ m) * (1 + |(Real.sqrt (p : ℝ))⁻¹|) ^ m) ^ p) ^ n :=
    pow_nonneg (pow_nonneg (mul_nonneg hM1_nn (by positivity)) p) n
  refine ⟨hG.1, ((g1E (fun t => (1 + |t|) ^ m) * (1 + |(Real.sqrt (p : ℝ))⁻¹|) ^ m) ^ p) ^ n * C,
    m, mul_nonneg hK_nn hC, fun x => ?_⟩
  have := hG.2 x; linarith

lemma matPolyGrowth_cons_slice {n p : ℕ} {f : (Fin (n + 1) → Fin p → ℝ) → ℝ}
    (hf : MatPolyGrowth (n + 1) p f) (x : Fin p → ℝ) :
    MatPolyGrowth n p (fun X => f (Fin.cons x X)) := by
  rcases hf with ⟨hfc, C, m, hC, hbd⟩
  refine ⟨hfc.comp (continuous_fin_cons continuous_const continuous_id),
    C * prodPoly m x, m, mul_nonneg hC (prodPoly_nonneg m x), fun X => ?_⟩
  have := hbd (Fin.cons x X); rw [matProdPoly_cons] at this; linarith

lemma designE_const (n p : ℕ) (c : ℝ) : designE n p (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [designE, ih, gaussRowE_const]

lemma designE_add {p : ℕ} :
    ∀ {n : ℕ} {f g : (Fin n → Fin p → ℝ) → ℝ}, MatPolyGrowth n p f → MatPolyGrowth n p g →
      designE n p (fun X => f X + g X) = designE n p f + designE n p g
  | 0, _, _, _, _ => rfl
  | n + 1, f, g, hf, hg => by
    simp only [designE]
    have hinner : (fun x => designE n p (fun X => f (Fin.cons x X) + g (Fin.cons x X)))
        = (fun x =>
          designE n p (fun X => f (Fin.cons x X)) + designE n p (fun X => g (Fin.cons x X))) := by
      ext x; exact designE_add (matPolyGrowth_cons_slice hf x) (matPolyGrowth_cons_slice hg x)
    rw [hinner, gaussRowE_add (polyGrowth_designE_cons hf) (polyGrowth_designE_cons hg)]

lemma designE_const_mul {p : ℕ} :
    ∀ {n : ℕ} (c : ℝ) {f : (Fin n → Fin p → ℝ) → ℝ}, MatPolyGrowth n p f →
      designE n p (fun X => c * f X) = c * designE n p f
  | 0, _, _, _ => rfl
  | n + 1, c, f, hf => by
    simp only [designE]
    have hinner : (fun x => designE n p (fun X => c * f (Fin.cons x X)))
        = (fun x => c * designE n p (fun X => f (Fin.cons x X))) := by
      ext x; exact designE_const_mul c (matPolyGrowth_cons_slice hf x)
    rw [hinner, gaussRowE_const_mul c (polyGrowth_designE_cons hf)]

lemma designE_mono {p : ℕ} :
    ∀ {n : ℕ} {f g : (Fin n → Fin p → ℝ) → ℝ}, MatPolyGrowth n p f → MatPolyGrowth n p g →
      (∀ X, f X ≤ g X) → designE n p f ≤ designE n p g
  | 0, _, _, _, _, hle => hle Fin.elim0
  | n + 1, f, g, hf, hg, hle => by
    simp only [designE]
    refine gaussRowE_mono (polyGrowth_designE_cons hf) (polyGrowth_designE_cons hg) fun x => ?_
    exact designE_mono (matPolyGrowth_cons_slice hf x) (matPolyGrowth_cons_slice hg x) (fun X =>
      hle _)

/-- Swapping `designE n p` with any `piE E2 d2` (covers both `signalE` and `noiseE`). -/
lemma designE_swap_piE {E2 : (ℝ → ℝ) → ℝ} (hE2 : IsLaw1 E2) (hsw : Law1Swap g1E E2) {p d2 : ℕ} :
    ∀ {n : ℕ} {F : (Fin n → Fin p → ℝ) × (Fin d2 → ℝ) → ℝ} {C : ℝ} {m : ℕ},
      Continuous F → 0 ≤ C →
      (∀ X v, |F (X, v)| ≤ C * matProdPoly m X * prodPoly m v) →
      designE n p (fun X => piE E2 d2 (fun v => F (X, v)))
        = piE E2 d2 (fun v => designE n p (fun X => F (X, v)))
  | 0, _, _, _, _, _, _ => rfl
  | n + 1, F, C, m, hF, hC, hbd => by
    change gaussRowE p (fun x => designE n p (fun X => piE E2 d2 (fun v => F (Fin.cons x X, v))))
      = piE E2 d2 (fun v => gaussRowE p (fun x => designE n p (fun X => F (Fin.cons x X, v))))
    have hstep1 : ∀ x : Fin p → ℝ,
        designE n p (fun X => piE E2 d2 (fun v => F (Fin.cons x X, v)))
          = piE E2 d2 (fun v => designE n p (fun X => F (Fin.cons x X, v))) := by
      intro x
      refine designE_swap_piE hE2 hsw
        (F := fun q : (Fin n → Fin p → ℝ) × (Fin d2 → ℝ) => F (Fin.cons x q.1, q.2))
        (C := C * prodPoly m x) (m := m)
        (hF.comp ((continuous_fin_cons continuous_const continuous_fst).prodMk continuous_snd))
        (mul_nonneg hC (prodPoly_nonneg m x)) fun X v => ?_
      have := hbd (Fin.cons x X) v; rw [matProdPoly_cons] at this; linarith
    have hrew : (fun x => designE n p (fun X => piE E2 d2 (fun v => F (Fin.cons x X, v))))
        = (fun x => piE E2 d2 (fun v => designE n p (fun X => F (Fin.cons x X, v)))) :=
      funext hstep1
    rw [hrew]
    have hcons : Continuous (fun q : ((Fin p → ℝ) × (Fin d2 → ℝ)) × (Fin n → Fin p → ℝ) =>
        (Fin.cons (α := fun _ => Fin p → ℝ) q.1.1 q.2, q.1.2)) :=
      (continuous_fin_cons (f :=
        fun q : ((Fin p → ℝ) × (Fin d2 → ℝ)) × (Fin n → Fin p → ℝ) => q.1.1)
        (g := fun q => q.2) (continuous_fst.comp continuous_fst) continuous_snd).prodMk
        (continuous_snd.comp continuous_fst)
    have hG := continuous_designE_param (p := p) (n := n)
      (F := fun q : ((Fin p → ℝ) × (Fin d2 → ℝ)) × (Fin n → Fin p → ℝ) =>
        F (Fin.cons q.1.1 q.2, q.1.2))
      (B := fun q : (Fin p → ℝ) × (Fin d2 → ℝ) => C * prodPoly m q.1 * prodPoly m q.2) (m := m)
      (hF.comp hcons)
      ((continuous_const.mul ((continuous_prodPoly m).comp continuous_fst)).mul
        ((continuous_prodPoly m).comp continuous_snd))
      (fun q => mul_nonneg (mul_nonneg hC (prodPoly_nonneg m q.1)) (prodPoly_nonneg m q.2))
      fun q X => by have := hbd (Fin.cons q.1 X) q.2; rw [matProdPoly_cons] at this; linarith
    have hM1_nn : 0 ≤ g1E (fun t => (1 + |t|) ^ m) :=
      g1E_nonneg (polyGrowth1_pow (polyGrowth1_add (polyGrowth1_const 1) polyGrowth1_abs) m)
        (fun _ => by positivity)
    have hK_nn : 0 ≤ ((g1E (fun t => (1 + |t|) ^ m) * (1 + |(Real.sqrt (p : ℝ))⁻¹|) ^ m) ^ p) ^ n :=
      pow_nonneg (pow_nonneg (mul_nonneg hM1_nn (by positivity)) p) n
    exact gaussRowE_swap_piE hE2 hsw hG.1 (mul_nonneg hK_nn hC)
      fun x v => by have := hG.2 (x, v); linarith


end SolveAll.SubaggingOptimalSubsampleSize
end

end

end Papers.subagging_optimal_k
