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

public import Papers.subagging_optimal_k.Part08

/-!
# Underparameterized Optimal Subsample Sizes in Infinite-Ensemble M-Estimator Subagging (Part 9)

Part 9 of 14 of the Lean 4 formalization of Hexagon `2612.01042v1`.
-/

namespace Papers.subagging_optimal_k

@[expose] public section

noncomputable section
open Filter Topology BigOperators Matrix
namespace SolveAll.SubaggingOptimalSubsampleSize

/-- Variational Schur-complement bound on diagonal entries of `(gramEps ε A)⁻¹`:
    for any `i : Fin m`, if `Q` is orthogonal with `(Qᵀ *ᵥ A j) l = 0` for all `j ≠ i` and `l.1 ≥
    r`, then
    `0 ≤ (gramEps ε A)⁻¹ i i ≤ (ε + ∑ l ≥ r, ((Qᵀ *ᵥ A i) l)^2)⁻¹`. -/
lemma gramEps_inv_diag_le {m p : ℕ} {ε : ℝ} (hε : 0 < ε) (A : Matrix (Fin m) (Fin p) ℝ)
    (i : Fin m) {Q : Matrix (Fin p) (Fin p) ℝ} (hQ : Qᵀ * Q = 1) {r : ℕ}
    (horth : ∀ j : Fin m, j ≠ i → ∀ l : Fin p, r ≤ l.val → (Qᵀ.mulVec (A j)) l = 0) :
    0 ≤ (gramEps ε A)⁻¹ i i ∧
      (gramEps ε A)⁻¹ i i ≤
        (ε + ∑ l : Fin p, if r ≤ l.val then ((Qᵀ.mulVec (A i)) l) ^ 2 else 0)⁻¹ := by
  let e : Fin m → ℝ := Pi.single i 1
  let u : Fin m → ℝ := (gramEps ε A)⁻¹.mulVec e
  have hui : u i = (gramEps ε A)⁻¹ i i := by
    dsimp [u, e]
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single i (fun j _ hji => by simp [Pi.single_eq_of_ne hji])
      (fun h => absurd (Finset.mem_univ i) h)]
    simp
  have hGu : (gramEps ε A).mulVec u = e := by
    dsimp [u]; rw [Matrix.mulVec_mulVec, gramEps_mul_inv hε A, Matrix.one_mulVec]
  have hquad : sqNorm (Aᵀ.mulVec u) + ε * sqNorm u = u i := by
    have h1 := dot_gramEps_mulVec ε A u
    rw [hGu] at h1
    have hde : dot u e = u i := by
      unfold dot; dsimp [e]
      rw [Finset.sum_eq_single i (fun j _ hji => by simp [Pi.single_eq_of_ne hji])
        (fun h => absurd (Finset.mem_univ i) h)]
      simp
    linarith
  have hu_ne : u ≠ 0 := by
    intro h0; rw [h0, Matrix.mulVec_zero] at hGu
    have := congrFun hGu i; simp [e] at this
  have hsq_pos : 0 < sqNorm u :=
    lt_of_le_of_ne (sqNorm_nonneg u) (fun h => hu_ne ((sqNorm_eq_zero_iff u).mp h.symm))
  have hui_pos : 0 < u i := by linarith [sqNorm_nonneg (Aᵀ.mulVec u), mul_pos hε hsq_pos]
  refine ⟨by rw [← hui]; exact le_of_lt hui_pos, ?_⟩
  let w : Fin m → ℝ := (u i)⁻¹ • u
  have hwi : w i = 1 := by
    change (u i)⁻¹ * u i = 1; exact inv_mul_cancel₀ hui_pos.ne'
  have hinv_eq : (u i)⁻¹ = sqNorm (Aᵀ.mulVec w) + ε * sqNorm w := by
    dsimp [w]; rw [Matrix.mulVec_smul, sqNorm_smul, sqNorm_smul]
    have : ((u i)⁻¹) ^ 2 * sqNorm (Aᵀ.mulVec u) + ε * (((u i)⁻¹) ^ 2 * sqNorm u)
        = ((u i)⁻¹) ^ 2 * (sqNorm (Aᵀ.mulVec u) + ε * sqNorm u) := by ring
    rw [this, hquad]; field_simp [hui_pos.ne']
  have hsq_w_ge : 1 ≤ sqNorm w := by
    have h1 : (w i) ^ 2 ≤ sqNorm w :=
      Finset.single_le_sum (fun j _ => sq_nonneg (w j)) (Finset.mem_univ i)
    rw [hwi, one_pow] at h1; exact h1
  have hQt_orth : (Qᵀ)ᵀ * Qᵀ = 1 := by rw [Matrix.transpose_transpose]; exact orth_mul_transpose hQ
  have hproj_ge : ∑ l : Fin p,
    (if r ≤ l.val then ((Qᵀ.mulVec (A i)) l) ^ 2 else 0) ≤ sqNorm (Aᵀ.mulVec w) := by
    rw [← sqNorm_mulVec_orth hQt_orth (Aᵀ.mulVec w)]
    unfold sqNorm
    refine Finset.sum_le_sum fun l _ => ?_
    split_ifs with hrl
    · have hcoord : (Qᵀ.mulVec (Aᵀ.mulVec w)) l = (Qᵀ.mulVec (A i)) l := by
        have hlin : Qᵀ.mulVec (Aᵀ.mulVec w) = fun t => ∑ j : Fin m, w j * (Qᵀ.mulVec (A j)) t := by
          ext t
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          refine Finset.sum_congr rfl fun s _ => by ring
        rw [hlin]
        dsimp only
        rw [Finset.sum_eq_single i (fun j _ hji => by rw [horth j hji l hrl, mul_zero])
          (fun h => absurd (Finset.mem_univ i) h), hwi, one_mul]
      rw [hcoord]
    · exact sq_nonneg _
  have hden_ge : ε + ∑ l : Fin p, (if r ≤ l.val then ((Qᵀ.mulVec (A i)) l) ^ 2 else 0) ≤ (u i)⁻¹ :=
    by
    linarith [mul_le_mul_of_nonneg_left hsq_w_ge (le_of_lt hε)]
  have hden_pos : 0 < ε + ∑ l : Fin p, (if r ≤ l.val then ((Qᵀ.mulVec (A i)) l) ^ 2 else 0) := by
    have hnn : 0 ≤ ∑ l : Fin p, (if r ≤ l.val then ((Qᵀ.mulVec (A i)) l) ^ 2 else 0) :=
      Finset.sum_nonneg fun l _ => by split_ifs <;> positivity
    linarith
  rw [← hui]
  have h := inv_anti₀ hden_pos hden_ge
  rwa [inv_inv] at h

/-- Expectation bound for `(ε + ∑_{l ≥ r} ((Qᵀ *ᵥ x) l)^2)⁻¹` under `x ~ N(0, I_p / p)` when `p -
r ≥ 3`. -/
lemma gaussRowE_inv_eps_add_tail_sq_le {p r : ℕ} (hr : r + 3 ≤ p) {ε : ℝ} (hε : 0 < ε)
    {Q : Matrix (Fin p) (Fin p) ℝ} (hQ : Qᵀ * Q = 1) :
    gaussRowE p (fun x => (ε + ∑ l : Fin p, if r ≤ l.val then ((Qᵀ.mulVec x) l) ^ 2 else 0)⁻¹)
      ≤ (p : ℝ) / (((p - r : ℕ) : ℝ) - 2) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQt_orth : (Qᵀ)ᵀ * Qᵀ = 1 := by rw [Matrix.transpose_transpose]; exact orth_mul_transpose hQ
  set s : ℝ := (Real.sqrt (p : ℝ))⁻¹
  have hs_sq : s ^ 2 = (p : ℝ)⁻¹ := by
    dsimp [s]; rw [inv_pow, Real.sq_sqrt (le_of_lt hp_pos)]
  -- Rotate `u ↦ Qᵀ *ᵥ u` via `gaussStdE_orth`
  unfold gaussRowE
  have hrot_eq : (fun u : Fin p → ℝ =>
        (ε + ∑ l : Fin p, if r ≤ l.val then ((Qᵀ.mulVec (s • u)) l) ^ 2 else 0)⁻¹)
      = fun u => (fun w : Fin p → ℝ =>
          (ε + ∑ l : Fin p, if r ≤ l.val then (s * w l) ^ 2 else 0)⁻¹) (Qᵀ.mulVec u) := by
    ext u; congr 1; congr 1; refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs
    · rw [Matrix.mulVec_smul]; rfl
    · rfl
  have hpg_w : PolyGrowth p (fun w : Fin p → ℝ =>
      (ε + ∑ l : Fin p, if r ≤ l.val then (s * w l) ^ 2 else 0)⁻¹) := by
    have hc_sum :
      Continuous (fun w : Fin p → ℝ => ∑ l : Fin p, if r ≤ l.val then (s * w l) ^ 2 else 0) :=
      continuous_finsetSum _ fun l _ => by
        split_ifs
        · exact (continuous_const.mul (continuous_apply l)).pow 2
        · exact continuous_const
    refine ⟨(continuous_const.add hc_sum).inv₀ (fun w => by
      have hnn : 0 ≤ ∑ l : Fin p, if r ≤ l.val then (s * w l) ^ 2 else 0 :=
        Finset.sum_nonneg fun l _ => by split_ifs <;> positivity
      exact ne_of_gt (by change 0 < ε + _; linarith)), ε⁻¹, 0, by positivity, fun w => ?_⟩
    have hnn : 0 ≤ ∑ l : Fin p, if r ≤ l.val then (s * w l) ^ 2 else 0 :=
      Finset.sum_nonneg fun l _ => by split_ifs <;> positivity
    rw [prodPoly_zero, mul_one, abs_of_pos (inv_pos.mpr (by linarith))]
    exact inv_anti₀ hε (by linarith)
  rw [hrot_eq, gaussStdE_orth hQt_orth hpg_w]
  -- Drop the first `r` unused coordinates using `piE_const` induction!
  let q : ℕ := p - r
  have hq3 : 3 ≤ q := by dsimp [q]; omega
  have hcast : ∀ (n m : ℕ) (eq : n = m) (g : (Fin m → ℝ) → ℝ),
      gaussStdE n (fun w => g (fun j => w (Fin.cast eq.symm j))) = gaussStdE m g := by
    intro n m eq; subst eq; intro g; rfl
  have hdrop : ∀ (a b : ℕ) (h : (Fin b → ℝ) → ℝ), PolyGrowth b h →
      gaussStdE (a + b) (fun w => h (fun j : Fin b => w ⟨a + j.val, by omega⟩)) = gaussStdE b h :=
        by
    intro a
    induction a with
    | zero =>
      intro b h _
      have heq : (fun w : Fin (0 + b) → ℝ => h (fun j : Fin b => w ⟨0 + j.val, by omega⟩))
          = fun w => h (fun j => w (Fin.cast (Nat.zero_add b).symm j)) := by
        ext w; congr 1; ext j; congr 1; exact Fin.ext (by simp)
      rw [heq]
      exact hcast (0 + b) b (Nat.zero_add b) h
    | succ a ih =>
      intro b h hh
      have hrew : gaussStdE (a + 1 + b) (fun w => h (fun j : Fin b => w ⟨a + 1 + j.val, by omega⟩))
          = gaussStdE ((a + b) + 1) (fun w =>
            h (fun j : Fin b => w (Fin.succ ⟨a + j.val, by omega⟩))) := by
        have hstep := hcast (a + 1 + b) ((a + b) + 1) (by omega)
          (fun w => h (fun j : Fin b => w (Fin.succ ⟨a + j.val, by omega⟩)))
        rw [← hstep]
        congr 1; ext w; congr 1; ext j; congr 1
        apply Fin.ext; simp; omega
      rw [hrew]
      change g1E (fun _ =>
        gaussStdE (a + b) (fun v => h (fun j : Fin b => v ⟨a + j.val, by omega⟩)))
        = gaussStdE b h
      rw [g1E_const]
      exact ih b h hh
  have hfact : ∀ w : Fin p → ℝ,
      (ε + ∑ l : Fin p, if r ≤ l.val then (s * w l) ^ 2 else 0)⁻¹
        = (p : ℝ) * ((p : ℝ) * ε + ∑ j : Fin q, (w ⟨r + j.val, by omega⟩) ^ 2)⁻¹ := by
    intro w
    have hsum_eq : ∑ l : Fin p, (if r ≤ l.val then (s * w l) ^ 2 else 0)
        = (p : ℝ)⁻¹ * ∑ j : Fin q, (w ⟨r + j.val, by omega⟩) ^ 2 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      have hbij : ∑ l ∈ Finset.univ.filter (fun l : Fin p => r ≤ l.val), (s * w l) ^ 2
          = ∑ j : Fin q, (s * w ⟨r + j.val, by omega⟩) ^ 2 := by
        refine Finset.sum_bij (fun l hl =>
          ⟨l.val - r, by have := (Finset.mem_filter.mp hl).2; dsimp [q]; omega⟩)
          (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro a ha b hb h
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          have hv := congrArg (Fin.val : Fin q → ℕ) h
          simp at hv
          exact Fin.ext (by omega)
        · intro j _
          refine ⟨⟨r + j.val, by omega⟩, by simp, Fin.ext (by simp)⟩
        · intro l hl
          have hrl := (Finset.mem_filter.mp hl).2
          have hidx : (⟨r + (l.val - r), by omega⟩ : Fin p) = l := Fin.ext (by dsimp; omega)
          rw [hidx]
      rw [hbij, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [mul_pow, hs_sq]
    rw [hsum_eq]
    have hden_pos : 0 < (p : ℝ) * ε + ∑ j : Fin q, (w ⟨r + j.val, by omega⟩) ^ 2 :=
      add_pos_of_pos_of_nonneg (mul_pos hp_pos hε) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hden2 : ε + (p : ℝ)⁻¹ * ∑ j : Fin q, (w ⟨r + j.val, by omega⟩) ^ 2
        = (p : ℝ)⁻¹ * ((p : ℝ) * ε + ∑ j : Fin q, (w ⟨r + j.val, by omega⟩) ^ 2) := by
      field_simp [hp_pos.ne']
    rw [hden2, mul_inv, inv_inv]
  have hpg_q0 : PolyGrowth q (fun u : Fin q → ℝ => ((p : ℝ) * ε + sqNorm u)⁻¹) := by
    refine ⟨(continuous_const.add continuous_sqNorm).inv₀ (fun u => ne_of_gt (by
      change 0 < (p : ℝ) * ε + sqNorm u
      have := mul_pos hp_pos hε; linarith [sqNorm_nonneg u])),
      ((p : ℝ) * ε)⁻¹, 0, by positivity, fun u => ?_⟩
    rw [prodPoly_zero, mul_one,
      abs_of_pos (inv_pos.mpr (by have := mul_pos hp_pos hε; linarith [sqNorm_nonneg u]))]
    exact inv_anti₀ (mul_pos hp_pos hε) (by linarith [sqNorm_nonneg u])
  have hpg_q : PolyGrowth q (fun u : Fin q → ℝ => (p : ℝ) * ((p : ℝ) * ε + sqNorm u)⁻¹) :=
    polyGrowth_const_mul (p : ℝ) hpg_q0
  have hp_eq : r + q = p := by dsimp [q]; omega
  have hcast_p : gaussStdE p (fun w => (ε + ∑ l : Fin p, if r ≤ l.val then (s * w l) ^ 2 else 0)⁻¹)
      = gaussStdE (r + q) (fun w =>
        (p : ℝ) * ((p : ℝ) * ε + sqNorm (fun j : Fin q => w ⟨r + j.val, by omega⟩))⁻¹) := by
    have h1 : (fun w : Fin p → ℝ => (ε + ∑ l : Fin p, if r ≤ l.val then (s * w l) ^ 2 else 0)⁻¹)
        = fun w => (fun v : Fin (r + q) → ℝ =>
            (p : ℝ) * ((p : ℝ) * ε + sqNorm (fun j : Fin q => v ⟨r + j.val, by omega⟩))⁻¹)
            (fun j => w (Fin.cast hp_eq.symm.symm j)) := by
      ext w
      rw [hfact w]
      rfl
    rw [h1]
    exact hcast p (r + q) hp_eq.symm
      (fun v : Fin (r + q) → ℝ =>
        (p : ℝ) * ((p : ℝ) * ε + sqNorm (fun j : Fin q => v ⟨r + j.val, by omega⟩))⁻¹)
  rw [hcast_p, hdrop r q _ hpg_q]
  unfold gaussStdE
  rw [piE_const_mul isLaw1_g1E (p : ℝ) hpg_q0]
  have hlap := gaussStdE_inv_eps_add_sqNorm_le hq3 (mul_pos hp_pos hε)
  change (p : ℝ) * gaussStdE q (fun u => ((p : ℝ) * ε + sqNorm u)⁻¹) ≤ (p : ℝ) / ((q : ℝ) - 2)
  calc
    (p : ℝ) * gaussStdE q (fun u => ((p : ℝ) * ε + sqNorm u)⁻¹)
        ≤ (p : ℝ) * (1 / ((q : ℝ) - 2)) := mul_le_mul_of_nonneg_left hlap (le_of_lt hp_pos)
    _ = (p : ℝ) / ((q : ℝ) - 2) := by ring

/-- Extract the top-`m` submatrix `X_{1..m}` from `X : Fin n → Fin p → ℝ` (for `m ≤ n`). -/
def subRows {n m p : ℕ} (hmn : m ≤ n) (X : Fin n → Fin p → ℝ) : Matrix (Fin m) (Fin p) ℝ :=
  fun i j => X ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩ j

lemma continuous_subRows {n m p : ℕ} (hmn : m ≤ n) :
    Continuous (fun X : Fin n → Fin p → ℝ => fun (i : Fin m) (j : Fin p) => subRows hmn X i j) :=
  continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply j).comp (continuous_apply (⟨i.val, lt_of_lt_of_le i.isLt hmn⟩ : Fin n))

/-- Expectation of each diagonal entry `(gramEps ε (subRows hmn X))⁻¹ i i` is at most `p / (p - m
- 1)`
    whenever `m + 2 ≤ p` and `m ≤ n`! -/
lemma designE_gramEps_inv_diag_le {n m p : ℕ} (hmn : m ≤ n) (hmp : m + 2 ≤ p)
    {ε : ℝ} (hε : 0 < ε) (i : Fin m) :
    designE n p (fun X => (gramEps ε (subRows hmn X))⁻¹ i i)
      ≤ (p : ℝ) / (((p - m : ℕ) : ℝ) - 1) := by
  have hn1 : 1 ≤ n := by have := i.isLt; omega
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  let iN : Fin (n' + 1) := ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩
  let f : (Fin (n' + 1) → Fin p → ℝ) → ℝ := fun X => (gramEps ε (subRows hmn X))⁻¹ i i
  have hf_pg : MatPolyGrowth (n' + 1) p f := by
    have hcont : Continuous f :=
      ((continuous_apply i).comp ((continuous_apply i).comp
        ((continuous_gramEps_inv hε).comp (continuous_subRows hmn))))
    refine ⟨hcont, ε⁻¹, 0, by positivity, fun X => ?_⟩
    have hbd := (gramEps_inv_bounds hε (subRows hmn X) (Pi.single i 1)).2.1
    have h1 : sqNorm (Pi.single i (1 : ℝ) : Fin m → ℝ) = 1 := by
      unfold sqNorm
      rw [Finset.sum_eq_single i (fun j _ hji => by simp [Pi.single_eq_of_ne hji])
        (fun h => absurd (Finset.mem_univ i) h)]
      simp
    rw [h1, mul_one] at hbd
    have hsq_ii : (f X) ^ 2 ≤ sqNorm ((gramEps ε (subRows hmn X))⁻¹.mulVec (Pi.single i 1)) := by
      have hcoord : ((gramEps ε (subRows hmn X))⁻¹.mulVec (Pi.single i 1)) i = f X := by
        dsimp [f]; simp only [Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single i (fun j _ hji => by simp [Pi.single_eq_of_ne hji])
          (fun h => absurd (Finset.mem_univ i) h)]
        simp
      rw [← hcoord]
      exact Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have habs : |f X| ≤ ε⁻¹ := by
      have hsq : |f X| ^ 2 ≤ ε⁻¹ ^ 2 := by rw [sq_abs]; linarith
      nlinarith [abs_nonneg (f X), inv_nonneg.mpr (le_of_lt hε)]
    simpa [matProdPoly, prodPoly_zero] using habs
  -- Swap row `iN` to row `0` and pull `gaussRowE p` inside `designE n' p`
  let σ := Equiv.swap (0 : Fin (n' + 1)) iN
  have hswap := designE_swap_fin (0 : Fin (n' + 1)) iN hf_pg
  have hpull := designE_cons_swap (matPolyGrowth_comp_perm σ hf_pg)
  rw [← hswap, hpull]
  -- Bound inner `gaussRowE p` for EVERY fixed `X' : Fin n' → Fin p → ℝ`
  have hinner_le : ∀ X' : Fin n' → Fin p → ℝ,
      gaussRowE p (fun x => f ((Fin.cons x X') ∘ σ)) ≤ (p : ℝ) / (((p - m : ℕ) : ℝ) - 1) := by
    intro X'
    -- Collect the `m - 1` rows `j ≠ i` from `X'` (none of them depend on `x`!)
    let otherIdx : Finset (Fin m) := Finset.univ.erase i
    have hcard_other : otherIdx.card = m - 1 := by simp [otherIdx]
    let e : Fin (m - 1) ≃ otherIdx :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard_other])).symm
    let rowOf : Fin m → Fin p → ℝ := fun j =>
      if hji : j = i then 0
      else
        let idx : Fin (n' + 1) := σ ⟨j.val, lt_of_lt_of_le j.isLt hmn⟩
        have hidx0 : idx ≠ 0 := by
          intro h0
          have h1 : σ idx = σ 0 := congrArg σ h0
          dsimp [idx, σ] at h1
          simp only [Equiv.swap_apply_self, Equiv.swap_apply_left] at h1
          exact hji (Fin.ext (by have := congrArg Fin.val h1; simpa [iN] using this))
        X' (idx.pred hidx0)
    have hrow_eq : ∀ (x : Fin p → ℝ) (j : Fin m), j ≠ i →
        subRows hmn ((Fin.cons x X') ∘ σ) j = rowOf j := by
      intro x j hji
      dsimp [subRows, rowOf]
      rw [dite_eq_right hji]
      set idx : Fin (n' + 1) := σ ⟨j.val, lt_of_lt_of_le j.isLt hmn⟩
      have hidx0 : idx ≠ 0 := by
        intro h0
        have h1 : σ idx = σ 0 := congrArg σ h0
        dsimp [idx, σ] at h1
        simp only [Equiv.swap_apply_self, Equiv.swap_apply_left] at h1
        exact hji (Fin.ext (by have := congrArg Fin.val h1; simpa [iN] using this))
      change (Fin.cons (α := fun _ => Fin p → ℝ) x X') idx = X' (idx.pred hidx0)
      have hcs := Fin.cons_succ (α := fun _ => Fin p → ℝ) x X' (idx.pred hidx0)
      rwa [Fin.succ_pred idx hidx0] at hcs
    have hrow_i : ∀ x : Fin p → ℝ, subRows hmn ((Fin.cons x X') ∘ σ) i = x := by
      intro x
      have hσi : σ ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩ = 0 := by
        dsimp [σ, iN]; exact Equiv.swap_apply_right 0 iN
      ext c
      change (Fin.cons (α := fun _ => Fin p → ℝ) x X') (σ ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩) c =
        x c
      rw [hσi]; simp
    obtain ⟨Q, r, hQ, hrm, hrp, hzero⟩ :=
      exists_orth_matrix_orth_to_vectors (fun s : Fin (m - 1) => rowOf (e s).val)
    have hpt : ∀ x : Fin p → ℝ,
        f ((Fin.cons x X') ∘ σ)
          ≤ (ε + ∑ l : Fin p, if r ≤ l.val then ((Qᵀ.mulVec x) l) ^ 2 else 0)⁻¹ := by
      intro x
      have hdiag :=
        (gramEps_inv_diag_le hε (subRows hmn ((Fin.cons x X') ∘ σ)) i hQ (r :=
        r) fun j hji l hrl => by
        rw [hrow_eq x j hji]
        have hmem : j ∈ otherIdx := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
        have := hzero (e.symm ⟨j, hmem⟩) l hrl
        simpa using this).2
      rwa [hrow_i x] at hdiag
    have hpg_lhs : PolyGrowth p (fun x => f ((Fin.cons x X') ∘ σ)) := by
      have hf' := matPolyGrowth_comp_perm σ hf_pg
      rcases hf' with ⟨hc, C, d, hC, hbd⟩
      refine ⟨hc.comp (continuous_fin_cons continuous_id continuous_const),
        C * matProdPoly d X', d, mul_nonneg hC (matProdPoly_nonneg d X'), fun x => ?_⟩
      have := hbd (Fin.cons x X'); rw [matProdPoly_cons] at this; linarith
    have hpg_rhs : PolyGrowth p (fun x : Fin p → ℝ =>
        (ε + ∑ l : Fin p, if r ≤ l.val then ((Qᵀ.mulVec x) l) ^ 2 else 0)⁻¹) := by
      have hc_sum :
        Continuous (fun x : Fin p → ℝ =>
        ∑ l : Fin p, if r ≤ l.val then ((Qᵀ.mulVec x) l) ^ 2 else 0) :=
        continuous_finsetSum _ fun l _ => by
          split_ifs
          · change Continuous (fun x : Fin p → ℝ => (∑ c : Fin p, Qᵀ l c * x c) ^ 2)
            exact ((continuous_finsetSum _ fun c _ =>
              continuous_const.mul (continuous_apply c))).pow 2
          · exact continuous_const
      refine ⟨(continuous_const.add hc_sum).inv₀ (fun x => by
        have hnn : 0 ≤ ∑ l : Fin p, if r ≤ l.val then ((Qᵀ.mulVec x) l) ^ 2 else 0 :=
          Finset.sum_nonneg fun l _ => by split_ifs <;> positivity
        exact ne_of_gt (by change 0 < ε + _; linarith)), ε⁻¹, 0, by positivity, fun x => ?_⟩
      have hnn : 0 ≤ ∑ l : Fin p, if r ≤ l.val then ((Qᵀ.mulVec x) l) ^ 2 else 0 :=
        Finset.sum_nonneg fun l _ => by split_ifs <;> positivity
      rw [prodPoly_zero, mul_one, abs_of_pos (inv_pos.mpr (by linarith))]
      exact inv_anti₀ hε (by linarith)
    have hmono := gaussRowE_mono hpg_lhs hpg_rhs hpt
    have hm1 : 1 ≤ m := by have := i.isLt; omega
    have hr3 : r + 3 ≤ p := by omega
    have hlap := gaussRowE_inv_eps_add_tail_sq_le hr3 hε hQ
    have hden_le : (((p - m : ℕ) : ℝ) - 1) ≤ (((p - r : ℕ) : ℝ) - 2) := by
      have hnat : p - m + 1 ≤ p - r := by omega
      have hreal : ((p - m : ℕ) : ℝ) + 1 ≤ ((p - r : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hden_pos : (0 : ℝ) < ((p - m : ℕ) : ℝ) - 1 := by
      have : (2 : ℝ) ≤ ((p - m : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ p - m)
      linarith
    have hdiv_le : (p : ℝ) / (((p - r : ℕ) : ℝ) - 2) ≤ (p : ℝ) / (((p - m : ℕ) : ℝ) - 1) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg p) hden_pos hden_le
    exact le_trans hmono (le_trans hlap hdiv_le)
  have houter_pg : MatPolyGrowth n' p (fun X' => gaussRowE p (fun x => f ((Fin.cons x X') ∘ σ))) :=
    by
    have hf' := matPolyGrowth_comp_perm σ hf_pg
    rcases hf' with ⟨hc, C, d, hC, hbd⟩
    have hG := continuous_gaussRowE_param (p := p)
      (F := fun q : (Fin n' → Fin p → ℝ) × (Fin p → ℝ) => f ((Fin.cons q.2 q.1) ∘ σ))
      (B := fun X' => C * matProdPoly d X') (m := d)
      (hc.comp (continuous_fin_cons continuous_snd continuous_fst))
      (continuous_const.mul (continuous_matProdPoly d))
      (fun X' => mul_nonneg hC (matProdPoly_nonneg d X'))
      fun X' x => by have := hbd (Fin.cons x X'); rw [matProdPoly_cons] at this; linarith
    have hM1_nn : 0 ≤ g1E (fun t => (1 + |t|) ^ d) :=
      g1E_nonneg (polyGrowth1_pow (polyGrowth1_add (polyGrowth1_const 1) polyGrowth1_abs) d)
        (fun _ => by positivity)
    refine ⟨hG.1, (g1E (fun t => (1 + |t|) ^ d) * (1 + |(Real.sqrt (p : ℝ))⁻¹|) ^ d) ^ p * C, d,
      mul_nonneg (pow_nonneg (mul_nonneg hM1_nn (by positivity)) p) hC, fun X' => ?_⟩
    have := hG.2 X'; linarith
  have hconst_nn : (0 : ℝ) ≤ (p : ℝ) / (((p - m : ℕ) : ℝ) - 1) := by
    have : (2 : ℝ) ≤ ((p - m : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ p - m)
    exact div_nonneg (Nat.cast_nonneg p) (by linarith)
  have hdm := designE_mono (g := fun _ => (p : ℝ) / (((p - m : ℕ) : ℝ) - 1)) houter_pg
    ⟨continuous_const, (p : ℝ) / (((p - m : ℕ) : ℝ) - 1), 0, hconst_nn, fun X' => by
      rw [abs_of_nonneg hconst_nn]; simp [matProdPoly, prodPoly_zero]⟩ hinner_le
  rwa [designE_const] at hdm

/-- Expectation of a quadratic form `z_{I₁}ᵀ B z_{I₁}` under `noiseE n` equals `sigmaSq * ∑ i, B i
i`. -/
lemma noiseE_quadForm {n m : ℕ} (hmn : m ≤ n) (B : Matrix (Fin m) (Fin m) ℝ) :
    noiseE n (fun z =>
      ∑ i : Fin m, ∑ j : Fin m,
      B i j * z ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩ * z ⟨j.val, lt_of_lt_of_le j.isLt hmn⟩)
      = sigmaSq * ∑ i : Fin m, B i i := by
  have hterm_pg : ∀ (i j : Fin m),
      PolyGrowth n (fun z : Fin n → ℝ =>
        B i j * z ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩ * z ⟨j.val, lt_of_lt_of_le j.isLt hmn⟩) := by
    intro i j
    refine ⟨(continuous_const.mul (continuous_apply _)).mul (continuous_apply _), |B i j|, 2,
      abs_nonneg _, fun z => ?_⟩
    rw [abs_mul, abs_mul]
    have h1 := abs_apply_le_prodPoly_one z ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩
    have h2 := abs_apply_le_prodPoly_one z ⟨j.val, lt_of_lt_of_le j.isLt hmn⟩
    have hprod : |z ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩| * |z ⟨j.val, lt_of_lt_of_le j.isLt hmn⟩| ≤
      prodPoly 2 z := by
      have hm := mul_le_mul h1 h2 (abs_nonneg _) (prodPoly_nonneg 1 z)
      rwa [← prodPoly_add] at hm
    have := mul_le_mul_of_nonneg_left hprod (abs_nonneg (B i j))
    linarith
  unfold noiseE
  rw [piE_finset_sum isLaw1_noise1E Finset.univ _ (fun i _ =>
    polyGrowth_finset_sum Finset.univ _ (fun j _ => hterm_pg i j))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [piE_finset_sum isLaw1_noise1E Finset.univ _ (fun j _ => hterm_pg i j)]
  rw [Finset.sum_eq_single i]
  · have heq :
      (fun z : Fin n → ℝ =>
      B i i * z ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩ * z ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩)
        = fun z => (fun t : ℝ => B i i * t ^ 2) (z ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩) := by
          ext z; ring
    rw [heq, piE_coord isLaw1_noise1E law1Swap_noise1E_noise1E _
      (polyGrowth1_const_mul _ (polyGrowth1_pow polyGrowth1_id 2)),
      noise1E_const_mul _ (polyGrowth1_pow polyGrowth1_id 2), noise1E_sq]; ring
  · intro j _ hji
    -- Off-diagonal: `i ≠ j`, factor via `piE_prod` (all other factors `= 1`)!
    let iN : Fin n := ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩
    let jN : Fin n := ⟨j.val, lt_of_lt_of_le j.isLt hmn⟩
    have hijN : iN ≠ jN :=
      fun h => hji (Fin.ext (by have := congrArg Fin.val h; simpa [iN, jN] using this)).symm
    let f : Fin n → ℝ → ℝ := fun l t => if l = iN then t else if l = jN then t else 1
    have hprod_eq : (fun z : Fin n → ℝ => B i j * z iN * z jN)
        = fun z => B i j * ∏ l : Fin n, f l (z l) := by
      ext z
      have h1 : ∏ l : Fin n, f l (z l) = f iN (z iN) * f jN (z jN) := by
        rw [Finset.prod_eq_mul iN jN hijN (fun l _ ⟨hli, hlj⟩ => by simp [f, hli, hlj])
          (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
      rw [h1]
      simp only [f, ↓reduceIte, hijN.symm]; ring
    have hf_pg : ∀ l : Fin n, PolyGrowth1 (f l) := fun l => by
      dsimp [f]; split_ifs
      · exact polyGrowth1_id
      · exact polyGrowth1_id
      · exact polyGrowth1_const 1
    have hpg_prod : PolyGrowth n (fun z : Fin n → ℝ => ∏ l : Fin n, f l (z l)) := by
      refine ⟨continuous_finsetProd _ fun l _ =>
        (hf_pg l).1.comp (continuous_apply l), 1, 1, zero_le_one, fun z => ?_⟩
      rw [one_mul, Finset.abs_prod]
      unfold prodPoly
      refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun l _ => ?_
      dsimp [f]; split_ifs <;> simp [pow_one]
    change piE noise1E n (fun z => B i j * z iN * z jN) = 0
    rw [hprod_eq, piE_const_mul isLaw1_noise1E _ hpg_prod, piE_prod isLaw1_noise1E f hf_pg]
    have h0 : ∏ l : Fin n, noise1E (f l) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ iN) ?_
      simp [f, noise1E_id]
    rw [h0, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Smooth ridge test vector `d_ε(X, z) = X_{I₁}ᵀ (X_{I₁} X_{I₁}ᵀ + ε I_m)⁻¹ z_{I₁}`. -/
def ridgeTestVec {n m p : ℕ} (hmn : m ≤ n) (ε : ℝ)
    (X : Fin n → Fin p → ℝ) (z : Fin n → ℝ) : Fin p → ℝ :=
  (subRows hmn X)ᵀ.mulVec ((gramEps ε (subRows hmn X))⁻¹.mulVec (fun i : Fin m =>
    z ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩))

lemma continuous_ridgeTestVec {n m p : ℕ} (hmn : m ≤ n) {ε : ℝ} (hε : 0 < ε) :
    Continuous (fun q : (Fin n → Fin p → ℝ) × (Fin p → ℝ) × (Fin n → ℝ) =>
      ridgeTestVec hmn ε q.1 q.2.2) := by
  unfold ridgeTestVec
  refine continuous_pi fun c => ?_
  change Continuous (fun q : (Fin n → Fin p → ℝ) × (Fin p → ℝ) × (Fin n → ℝ) =>
    ∑ i : Fin m, (subRows hmn q.1) i c *
      ∑ j : Fin m, (gramEps ε (subRows hmn q.1))⁻¹ i j * q.2.2 ⟨j.val, lt_of_lt_of_le j.isLt hmn⟩)
  refine continuous_finsetSum _ fun i _ =>
    Continuous.mul ?_ (continuous_finsetSum _ fun j _ => Continuous.mul ?_ ?_)
  · exact (continuous_apply c).comp ((continuous_apply (⟨i.val, lt_of_lt_of_le i.isLt hmn⟩ :
      Fin n)).comp continuous_fst)
  · exact (continuous_apply j).comp ((continuous_apply i).comp
      ((continuous_gramEps_inv hε).comp ((continuous_subRows hmn).comp continuous_fst)))
  · exact (continuous_apply (⟨j.val, lt_of_lt_of_le j.isLt hmn⟩ :
      Fin n)).comp (continuous_snd.comp continuous_snd)

/-- Part 2a core moment bounds for `ridgeTestVec`:
    (1) `E[‖d_ε‖₂²] ≤ m * (p / (p - m - 1)) * σ²`,
    (2) `E[∑_{i < m} (z_i - ⟨x_i, d_ε⟩)²] ≤ ε * m * (p / (p - m - 1)) * σ²`. -/
lemma dataE_ridgeTestVec_bounds {n m p : ℕ} (hmn : m ≤ n) (hmp : m + 2 ≤ p) {ε : ℝ} (hε : 0 < ε) :
    dataE n p (fun X _ z => sqNorm (ridgeTestVec hmn ε X z))
      ≤ (m : ℝ) * ((p : ℝ) / (((p - m : ℕ) : ℝ) - 1)) * sigmaSq ∧
    dataE n p (fun X _ z => ∑ i : Fin m, (z ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩
        - dot (X ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩) (ridgeTestVec hmn ε X z)) ^ 2)
      ≤ ε * (m : ℝ) * ((p : ℝ) / (((p - m : ℕ) : ℝ) - 1)) * sigmaSq := by
  let vOf : (Fin n → ℝ) → Fin m → ℝ := fun z i => z ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩
  let qForm : (Fin n → Fin p → ℝ) → (Fin n → ℝ) → ℝ := fun X z =>
    dot (vOf z) ((gramEps ε (subRows hmn X))⁻¹.mulVec (vOf z))
  -- Pointwise bounds: `sqNorm d_ε ≤ qForm` and `sqNorm (vOf z - A d_ε) ≤ ε * qForm`
  have hpt : ∀ X z,
      sqNorm (ridgeTestVec hmn ε X z) ≤ qForm X z ∧
      (∑ i : Fin m, (z ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩
          - dot (X ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩) (ridgeTestVec hmn ε X z)) ^ 2)
        ≤ ε * qForm X z := by
    intro X z
    have hb := gramEps_inv_bounds hε (subRows hmn X) (vOf z)
    have hq_eq : sqNorm (ridgeTestVec hmn ε X z) +
      ε * sqNorm ((gramEps ε (subRows hmn X))⁻¹.mulVec (vOf z))
        = qForm X z := hb.1
    have hres_eq : (∑ i : Fin m, (z ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩
          - dot (X ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩) (ridgeTestVec hmn ε X z)) ^ 2)
        = ε ^ 2 * sqNorm ((gramEps ε (subRows hmn X))⁻¹.mulVec (vOf z)) := by
      have hvec : (fun i : Fin m => z ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩
            - dot (X ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩) (ridgeTestVec hmn ε X z))
          = vOf z - (subRows hmn X).mulVec (ridgeTestVec hmn ε X z) := by
        ext i; rfl
      change sqNorm (fun i : Fin m => z ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩
          - dot (X ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩) (ridgeTestVec hmn ε X z)) = _
      rw [hvec]
      unfold ridgeTestVec
      rw [hb.2.2.2, sqNorm_smul]
    constructor
    · linarith
        [mul_nonneg (le_of_lt hε) (sqNorm_nonneg ((gramEps ε (subRows hmn X))⁻¹.mulVec (vOf z)))]
    · rw [hres_eq]
      have h1 : ε * sqNorm ((gramEps ε (subRows hmn X))⁻¹.mulVec (vOf z)) ≤ qForm X z := by
        linarith [sqNorm_nonneg (ridgeTestVec hmn ε X z)]
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hε)
      linarith [show ε * (ε * sqNorm ((gramEps ε (subRows hmn X))⁻¹.mulVec (vOf z)))
        = ε ^ 2 * sqNorm ((gramEps ε (subRows hmn X))⁻¹.mulVec (vOf z)) by ring]
  -- `DataPolyGrowth` for `sqNorm d_ε`, `sqNorm res`, and `qForm`
  have hsq_vOf : ∀ z : Fin n → ℝ, sqNorm (vOf z) ≤ prodPoly 2 z := by
    intro z
    have h1 : sqNorm (vOf z) ≤ sqNorm z := by
      unfold sqNorm vOf
      have hsub : ∑ i : Fin m, (z ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩) ^ 2
          = ∑ l ∈ Finset.univ.filter (fun l : Fin n => l.val < m), (z l) ^ 2 := by
        symm
        refine Finset.sum_bij (fun l hl => ⟨l.val, (Finset.mem_filter.mp hl).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
          (fun i _ => ⟨⟨i.val, lt_of_lt_of_le i.isLt hmn⟩, by simp [i.isLt], Fin.ext rfl⟩)
          (fun _ _ => rfl)
      rw [hsub]
      exact Finset.sum_le_univ_sum_of_nonneg fun l => sq_nonneg (z l)
    exact le_trans h1 (sqNorm_le_prodPoly_two z)
  have hqForm_le : ∀ X z, 0 ≤ qForm X z ∧ qForm X z ≤ ε⁻¹ * prodPoly 2 z := by
    intro X z
    have hb := gramEps_inv_bounds hε (subRows hmn X) (vOf z)
    have hnn : 0 ≤ qForm X z := by
      have h1 : sqNorm ((subRows hmn X)ᵀ.mulVec ((gramEps ε (subRows hmn X))⁻¹.mulVec (vOf z)))
          + ε * sqNorm ((gramEps ε (subRows hmn X))⁻¹.mulVec (vOf z)) = qForm X z := hb.1
      linarith
        [sqNorm_nonneg ((subRows hmn X)ᵀ.mulVec ((gramEps ε (subRows hmn X))⁻¹.mulVec (vOf z))),
        mul_nonneg (le_of_lt hε) (sqNorm_nonneg ((gramEps ε (subRows hmn X))⁻¹.mulVec (vOf z)))]
    have hcs := le_trans (le_abs_self _) (abs_dot_le_sqrt_mul_sqrt (vOf z)
      ((gramEps ε (subRows hmn X))⁻¹.mulVec (vOf z)))
    have hrt : Real.sqrt (sqNorm ((gramEps ε (subRows hmn X))⁻¹.mulVec (vOf z)))
        ≤ ε⁻¹ * Real.sqrt (sqNorm (vOf z)) := by
      have := Real.sqrt_le_sqrt hb.2.1
      rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr (le_of_lt hε))] at this
    have hub : qForm X z ≤ ε⁻¹ * sqNorm (vOf z) := by
      calc
        qForm X z ≤ Real.sqrt (sqNorm (vOf z)) * (ε⁻¹ * Real.sqrt (sqNorm (vOf z))) :=
          le_trans hcs (mul_le_mul_of_nonneg_left hrt (Real.sqrt_nonneg _))
        _ = ε⁻¹ * (Real.sqrt (sqNorm (vOf z)) * Real.sqrt (sqNorm (vOf z))) := by ring
        _ = ε⁻¹ * sqNorm (vOf z) := by rw [Real.mul_self_sqrt (sqNorm_nonneg _)]
    exact ⟨hnn, le_trans hub (mul_le_mul_of_nonneg_left (hsq_vOf z) (inv_nonneg.mpr (le_of_lt hε)))⟩
  have hpg_q : DataPolyGrowth n p (fun X _ z => qForm X z) := by
    have hcont :
      Continuous (fun q : (Fin n → Fin p → ℝ) × (Fin p → ℝ) × (Fin n → ℝ) => qForm q.1 q.2.2) := by
      unfold qForm dot
      simp only [Matrix.mulVec, dotProduct, vOf]
      refine continuous_finsetSum _ fun i _ => Continuous.mul
        ((continuous_apply (⟨i.val, lt_of_lt_of_le i.isLt hmn⟩ :
          Fin n)).comp (continuous_snd.comp continuous_snd))
        (continuous_finsetSum _ fun j _ => Continuous.mul
          ((continuous_apply j).comp ((continuous_apply i).comp
            ((continuous_gramEps_inv hε).comp ((continuous_subRows hmn).comp continuous_fst))))
          ((continuous_apply (⟨j.val, lt_of_lt_of_le j.isLt hmn⟩ :
            Fin n)).comp (continuous_snd.comp continuous_snd)))
    refine ⟨hcont, ε⁻¹, 2, by positivity, fun X θ z => ?_⟩
    rw [abs_of_nonneg (hqForm_le X z).1]
    have h1 := (hqForm_le X z).2
    have h2 := one_le_matProdPoly 2 X
    have h3 := one_le_prodPoly 2 θ
    have h4 : 1 ≤ matProdPoly 2 X * prodPoly 2 θ := by nlinarith
    have h5 : prodPoly 2 z ≤ matProdPoly 2 X * prodPoly 2 θ * prodPoly 2 z := by
      nlinarith [prodPoly_nonneg 2 z]
    have := mul_le_mul_of_nonneg_left h5 (inv_nonneg.mpr (le_of_lt hε))
    linarith
  have hpg_d : DataPolyGrowth n p (fun X _ z => sqNorm (ridgeTestVec hmn ε X z)) := by
    refine ⟨continuous_sqNorm.comp (continuous_ridgeTestVec hmn hε), ε⁻¹, 2, by positivity,
      fun X θ z => ?_⟩
    rw [abs_of_nonneg (sqNorm_nonneg _)]
    have h1 := le_trans (hpt X z).1 (hqForm_le X z).2
    have h2 := one_le_matProdPoly 2 X
    have h3 := one_le_prodPoly 2 θ
    have h4 : 1 ≤ matProdPoly 2 X * prodPoly 2 θ := by nlinarith
    have h5 : prodPoly 2 z ≤ matProdPoly 2 X * prodPoly 2 θ * prodPoly 2 z := by
      nlinarith [prodPoly_nonneg 2 z]
    have := mul_le_mul_of_nonneg_left h5 (inv_nonneg.mpr (le_of_lt hε))
    linarith
  have hpg_res : DataPolyGrowth n p (fun X _ z => ∑ i : Fin m, (z ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩
      - dot (X ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩) (ridgeTestVec hmn ε X z)) ^ 2) := by
    have hcont : Continuous (fun q : (Fin n → Fin p → ℝ) × (Fin p → ℝ) × (Fin n → ℝ) =>
        ∑ i : Fin m, (q.2.2 ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩
          - dot (q.1 ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩) (ridgeTestVec hmn ε q.1 q.2.2)) ^ 2) := by
      refine continuous_finsetSum _ fun i _ => Continuous.pow ?_ 2
      have hdot : Continuous (fun q : (Fin n → Fin p → ℝ) × (Fin p → ℝ) × (Fin n → ℝ) =>
          dot (q.1 ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩) (ridgeTestVec hmn ε q.1 q.2.2)) :=
        continuous_dot.comp (((continuous_apply ⟨i.val,
          lt_of_lt_of_le i.isLt hmn⟩).comp continuous_fst).prodMk
          (continuous_ridgeTestVec hmn hε))
      exact ((continuous_apply ⟨i.val,
        lt_of_lt_of_le i.isLt hmn⟩).comp (continuous_snd.comp continuous_snd)).sub hdot
    refine ⟨hcont, 1, 2, zero_le_one, fun X θ z => ?_⟩
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _), one_mul]
    have h1 := le_trans (hpt X z).2 (mul_le_mul_of_nonneg_left (hqForm_le X z).2 (le_of_lt hε))
    rw [← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul] at h1
    have h2 := one_le_matProdPoly 2 X
    have h3 := one_le_prodPoly 2 θ
    have h4 : 1 ≤ matProdPoly 2 X * prodPoly 2 θ := by nlinarith
    have h5 : prodPoly 2 z ≤ matProdPoly 2 X * prodPoly 2 θ * prodPoly 2 z := by
      nlinarith [prodPoly_nonneg 2 z]
    linarith
  -- Compute `dataE[qForm] ≤ m * (p / (p - m - 1)) * sigmaSq`
  have hEq : dataE n p (fun X _ z => qForm X z) ≤
    (m : ℝ) * ((p : ℝ) / (((p - m : ℕ) : ℝ) - 1)) * sigmaSq := by
    have hnoise : ∀ X : Fin n → Fin p → ℝ,
        noiseE n (fun z => qForm X z) = sigmaSq * ∑ i : Fin m, (gramEps ε (subRows hmn X))⁻¹ i i :=
          by
      intro X
      have heq : (fun z => qForm X z)
          = fun z => ∑ i : Fin m, ∑ j : Fin m,
              (gramEps ε (subRows hmn X))⁻¹ i j * z ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩ *
                z ⟨j.val, lt_of_lt_of_le j.isLt hmn⟩ := by
        ext z
        unfold qForm dot vOf
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [heq]
      exact noiseE_quadForm hmn ((gramEps ε (subRows hmn X))⁻¹)
    unfold dataE
    have hrew : (fun X => signalE p (fun _ => noiseE n (fun z => qForm X z)))
        = fun X => sigmaSq * ∑ i : Fin m, (gramEps ε (subRows hmn X))⁻¹ i i := by
      ext X; rw [hnoise X]; unfold signalE gaussStdE; rw [piE_const isLaw1_g1E]
    rw [hrew]
    have hpg_diag : ∀ i : Fin m, MatPolyGrowth n p (fun X => (gramEps ε (subRows hmn X))⁻¹ i i) :=
      by
      intro i
      refine ⟨((continuous_apply i).comp ((continuous_apply i).comp
        ((continuous_gramEps_inv hε).comp (continuous_subRows hmn)))), ε⁻¹, 0, by positivity,
          fun X => ?_⟩
      have hb := (gramEps_inv_bounds hε (subRows hmn X) (Pi.single i 1)).2.1
      have h1 : sqNorm (Pi.single i (1 : ℝ) : Fin m → ℝ) = 1 := by
        unfold sqNorm
        rw [Finset.sum_eq_single i (fun j _ hji => by simp [Pi.single_eq_of_ne hji])
          (fun h => absurd (Finset.mem_univ i) h)]; simp
      rw [h1, mul_one] at hb
      have hcoord : ((gramEps ε (subRows hmn X))⁻¹.mulVec (Pi.single i 1)) i
          = (gramEps ε (subRows hmn X))⁻¹ i i := by
        simp only [Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single i (fun j _ hji => by simp [Pi.single_eq_of_ne hji])
          (fun h => absurd (Finset.mem_univ i) h)]; simp
      have hsq : ((gramEps ε (subRows hmn X))⁻¹ i i) ^ 2 ≤ ε⁻¹ ^ 2 := by
        rw [← hcoord];
          exact le_trans (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) hb
      have habs : |(gramEps ε (subRows hmn X))⁻¹ i i| ≤ ε⁻¹ := by
        rw [← sq_abs] at hsq;
          nlinarith [abs_nonneg ((gramEps ε (subRows hmn X))⁻¹ i i), inv_nonneg.mpr (le_of_lt hε)]
      simpa [matProdPoly, prodPoly_zero] using habs
    have hpg_sum : MatPolyGrowth n p (fun X => ∑ i : Fin m, (gramEps ε (subRows hmn X))⁻¹ i i) := by
      refine ⟨continuous_finsetSum _ fun i _ =>
        (hpg_diag i).1, (m : ℝ) * ε⁻¹, 0, by positivity, fun X => ?_⟩
      calc
        |∑ i : Fin m, (gramEps ε (subRows hmn X))⁻¹ i i|
            ≤ ∑ i : Fin m, |(gramEps ε (subRows hmn X))⁻¹ i i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin m, ε⁻¹ := Finset.sum_le_sum fun i _ => by
              have h := (hpg_diag i).2; rcases h with ⟨C, d, hC, hb⟩
              -- Use direct bound from `hpg_diag`? Simpler: repeat 3-line bound!
              have hb' := (gramEps_inv_bounds hε (subRows hmn X) (Pi.single i 1)).2.1
              have h1 : sqNorm (Pi.single i (1 : ℝ) : Fin m → ℝ) = 1 := by
                unfold sqNorm
                rw [Finset.sum_eq_single i (fun j _ hji => by simp [Pi.single_eq_of_ne hji])
                  (fun h => absurd (Finset.mem_univ i) h)]; simp
              rw [h1, mul_one] at hb'
              have hcoord : ((gramEps ε (subRows hmn X))⁻¹.mulVec (Pi.single i 1)) i
                  = (gramEps ε (subRows hmn X))⁻¹ i i := by
                simp only [Matrix.mulVec, dotProduct]
                rw [Finset.sum_eq_single i (fun j _ hji => by simp [Pi.single_eq_of_ne hji])
                  (fun h => absurd (Finset.mem_univ i) h)]; simp
              have hsq : ((gramEps ε (subRows hmn X))⁻¹ i i) ^ 2 ≤ ε⁻¹ ^ 2 := by
                rw [← hcoord];
                  exact le_trans (Finset.single_le_sum (fun _ _ =>
                  sq_nonneg _) (Finset.mem_univ i)) hb'
              rw [← sq_abs] at hsq
              nlinarith [abs_nonneg ((gramEps ε (subRows hmn X))⁻¹ i i),
                inv_nonneg.mpr (le_of_lt hε)]
        _ = (m : ℝ) * ε⁻¹ * matProdPoly 0 X := by simp [matProdPoly, prodPoly_zero]
    rw [designE_const_mul sigmaSq hpg_sum]
    have hdesign_sum : designE n p (fun X => ∑ i : Fin m, (gramEps ε (subRows hmn X))⁻¹ i i)
        = ∑ i : Fin m, designE n p (fun X => (gramEps ε (subRows hmn X))⁻¹ i i) := by
      have hgen : ∀ (s : Finset (Fin m)),
          designE n p (fun X => ∑ i ∈ s, (gramEps ε (subRows hmn X))⁻¹ i i)
            = ∑ i ∈ s, designE n p (fun X => (gramEps ε (subRows hmn X))⁻¹ i i) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [designE_const]
        | insert a s has ih =>
          have hsub_pg : MatPolyGrowth n p (fun X => ∑ i ∈ s, (gramEps ε (subRows hmn X))⁻¹ i i) :=
            by
            refine ⟨continuous_finsetSum _ fun i _ =>
              (hpg_diag i).1, (s.card : ℝ) * ε⁻¹, 0, by positivity, fun X => ?_⟩
            calc
              |∑ i ∈ s, (gramEps ε (subRows hmn X))⁻¹ i i|
                  ≤ ∑ i ∈ s, |(gramEps ε (subRows hmn X))⁻¹ i i| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _i ∈ s, ε⁻¹ := Finset.sum_le_sum fun i _ => by
                    have hb' := (gramEps_inv_bounds hε (subRows hmn X) (Pi.single i 1)).2.1
                    have h1 : sqNorm (Pi.single i (1 : ℝ) : Fin m → ℝ) = 1 := by
                      unfold sqNorm
                      rw [Finset.sum_eq_single i (fun j _ hji => by simp [Pi.single_eq_of_ne hji])
                        (fun h => absurd (Finset.mem_univ i) h)]; simp
                    rw [h1, mul_one] at hb'
                    have hcoord : ((gramEps ε (subRows hmn X))⁻¹.mulVec (Pi.single i 1)) i
                        = (gramEps ε (subRows hmn X))⁻¹ i i := by
                      simp only [Matrix.mulVec, dotProduct]
                      rw [Finset.sum_eq_single i (fun j _ hji => by simp [Pi.single_eq_of_ne hji])
                        (fun h => absurd (Finset.mem_univ i) h)]; simp
                    have hsq : ((gramEps ε (subRows hmn X))⁻¹ i i) ^ 2 ≤ ε⁻¹ ^ 2 := by
                      rw [← hcoord];
                        exact le_trans (Finset.single_le_sum (fun _ _ =>
                        sq_nonneg _) (Finset.mem_univ i)) hb'
                    rw [← sq_abs] at hsq
                    nlinarith [abs_nonneg ((gramEps ε (subRows hmn X))⁻¹ i i),
                      inv_nonneg.mpr (le_of_lt hε)]
              _ = (s.card : ℝ) * ε⁻¹ * matProdPoly 0 X := by simp [matProdPoly, prodPoly_zero]
          have heq :
            (fun X : Fin n → Fin p → ℝ => ∑ i ∈ insert a s, (gramEps ε (subRows hmn X))⁻¹ i i)
              = fun X : Fin n → Fin p → ℝ =>
                (gramEps ε (subRows hmn X))⁻¹ a a + ∑ i ∈ s, (gramEps ε (subRows hmn X))⁻¹ i i := by
            ext X; exact Finset.sum_insert has
          rw [heq, designE_add (hpg_diag a) hsub_pg, ih, Finset.sum_insert has]
      exact hgen Finset.univ
    rw [hdesign_sum]
    have hsum_le : ∑ i : Fin m, designE n p (fun X => (gramEps ε (subRows hmn X))⁻¹ i i)
        ≤ (m : ℝ) * ((p : ℝ) / (((p - m : ℕ) : ℝ) - 1)) := by
      have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
        designE_gramEps_inv_diag_le hmn hmp hε i
      simpa using this
    calc
      sigmaSq * ∑ i : Fin m, designE n p (fun X => (gramEps ε (subRows hmn X))⁻¹ i i)
          ≤ sigmaSq * ((m : ℝ) * ((p : ℝ) / (((p - m : ℕ) : ℝ) - 1))) :=
            mul_le_mul_of_nonneg_left hsum_le (le_of_lt sigmaSq_pos)
      _ = (m : ℝ) * ((p : ℝ) / (((p - m : ℕ) : ℝ) - 1)) * sigmaSq := by ring
  constructor
  · exact le_trans (dataE_mono hpg_d hpg_q (fun X _ z => (hpt X z).1)) hEq
  · have hm := dataE_mono hpg_res (dataPolyGrowth_const_mul ε hpg_q) (fun X _ z => (hpt X z).2)
    rw [dataE_const_mul ε hpg_q] at hm
    calc
      dataE n p (fun X _ z => ∑ i : Fin m, (z ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩
          - dot (X ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩) (ridgeTestVec hmn ε X z)) ^ 2)
          ≤ ε * dataE n p (fun X _ z => qForm X z) := hm
      _ ≤ ε * ((m : ℝ) * ((p : ℝ) / (((p - m : ℕ) : ℝ) - 1)) * sigmaSq) :=
            mul_le_mul_of_nonneg_left hEq (le_of_lt hε)
      _ = ε * (m : ℝ) * ((p : ℝ) / (((p - m : ℕ) : ℝ) - 1)) * sigmaSq := by ring

/-- Out-of-block row independence: for `i : Fin n` with `m ≤ i.1`,
    `E[(⟨X i, d_ε⟩)²] = p⁻¹ * E[‖d_ε‖₂²]`. -/
lemma dataE_dot_out_row_sq {n m p : ℕ} (hmn : m ≤ n) {ε : ℝ} (hε : 0 < ε)
    (i : Fin n) (him : m ≤ i.val) :
    dataE n p (fun X _ z => (dot (X i) (ridgeTestVec hmn ε X z)) ^ 2)
      = (p : ℝ)⁻¹ * dataE n p (fun X _ z => sqNorm (ridgeTestVec hmn ε X z)) := by
  have hn1 : 1 ≤ n := by have := i.isLt; omega
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  -- Swap `designE` inside `signalE`/`noiseE`? Even cleaner: at fixed `z`, `X ↦ (dot (X i) (d_ε X
  -- z))^2`
  -- Wait: swap `designE` and `noiseE` so `z` is fixed, then pull out row `i`!
  have hpg_dot2 :
    DataPolyGrowth (n' + 1) p (fun X _ z => (dot (X i) (ridgeTestVec hmn ε X z)) ^ 2) := by
    have hcont :
      Continuous (fun q : (Fin (n' + 1) → Fin p → ℝ) × (Fin p → ℝ) × (Fin (n' + 1) → ℝ) =>
        (dot (q.1 i) (ridgeTestVec hmn ε q.1 q.2.2)) ^ 2) :=
      (continuous_dot.comp
        (((continuous_apply i).comp continuous_fst).prodMk (continuous_ridgeTestVec hmn hε))).pow 2
    refine ⟨hcont, ε⁻¹, 4, by positivity, fun X θ z => ?_⟩
    rw [abs_of_nonneg (sq_nonneg _)]
    have hcs : (dot (X i) (ridgeTestVec hmn ε X z)) ^ 2 ≤
      sqNorm (X i) * sqNorm (ridgeTestVec hmn ε X z) := by
      have h1 := abs_dot_le_sqrt_mul_sqrt (X i) (ridgeTestVec hmn ε X z)
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rwa [sq_abs, mul_pow, Real.sq_sqrt (sqNorm_nonneg _), Real.sq_sqrt (sqNorm_nonneg _)] at h2
    have hXi : sqNorm (X i) ≤ matProdPoly 2 X :=
      le_trans (sqNorm_le_prodPoly_two (X i)) (prodPoly_row_le_matProdPoly 2 X i)
    have hd : sqNorm (ridgeTestVec hmn ε X z) ≤ ε⁻¹ * prodPoly 2 z := by
      have hb :=
        (gramEps_inv_bounds hε (subRows hmn X) (fun l : Fin m =>
        z ⟨l.val, lt_of_lt_of_le l.isLt hmn⟩)).2.2.1
      have hv : sqNorm (fun l : Fin m => z ⟨l.val, lt_of_lt_of_le l.isLt hmn⟩) ≤ prodPoly 2 z := by
        have h1 : sqNorm (fun l : Fin m => z ⟨l.val, lt_of_lt_of_le l.isLt hmn⟩) ≤ sqNorm z := by
          unfold sqNorm
          have hsub : ∑ l : Fin m, (z ⟨l.val, lt_of_lt_of_le l.isLt hmn⟩) ^ 2
              = ∑ r ∈ Finset.univ.filter (fun r : Fin (n' + 1) => r.val < m), (z r) ^ 2 := by
            symm
            refine Finset.sum_bij (fun r hr => ⟨r.val, (Finset.mem_filter.mp hr).2⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun a _ b _ h => Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
              (fun l _ => ⟨⟨l.val, lt_of_lt_of_le l.isLt hmn⟩, by simp [l.isLt], Fin.ext rfl⟩)
              (fun _ _ => rfl)
          rw [hsub]
          exact Finset.sum_le_univ_sum_of_nonneg fun r => sq_nonneg (z r)
        exact le_trans h1 (sqNorm_le_prodPoly_two z)
      exact le_trans hb (mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr (le_of_lt hε)))
    have hprod := mul_le_mul hXi hd (sqNorm_nonneg _) (matProdPoly_nonneg 2 X)
    have hX4 : matProdPoly 2 X ≤ matProdPoly 4 X := matProdPoly_mono (by norm_num) X
    have hz4 : prodPoly 2 z ≤ prodPoly 4 z := prodPoly_mono (by norm_num) z
    have hth : 1 ≤ prodPoly 4 θ := one_le_prodPoly 4 θ
    have h1 : matProdPoly 2 X * prodPoly 2 z ≤ matProdPoly 4 X * prodPoly 4 θ * prodPoly 4 z := by
      have ha := mul_le_mul hX4 hz4 (prodPoly_nonneg 2 z) (matProdPoly_nonneg 4 X)
      have hb : matProdPoly 4 X * prodPoly 4 z ≤ matProdPoly 4 X * prodPoly 4 θ * prodPoly 4 z := by
        nlinarith [mul_nonneg (matProdPoly_nonneg 4 X) (prodPoly_nonneg 4 z)]
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hε))
    linarith
  have hpg_d : DataPolyGrowth (n' + 1) p (fun X _ z => sqNorm (ridgeTestVec hmn ε X z)) := by
    refine ⟨continuous_sqNorm.comp (continuous_ridgeTestVec hmn hε), ε⁻¹, 2, by positivity,
      fun X θ z => ?_⟩
    rw [abs_of_nonneg (sqNorm_nonneg _)]
    have hb :=
      (gramEps_inv_bounds hε (subRows hmn X) (fun l : Fin m =>
      z ⟨l.val, lt_of_lt_of_le l.isLt hmn⟩)).2.2.1
    have hv : sqNorm (fun l : Fin m => z ⟨l.val, lt_of_lt_of_le l.isLt hmn⟩) ≤ prodPoly 2 z := by
      have h1 : sqNorm (fun l : Fin m => z ⟨l.val, lt_of_lt_of_le l.isLt hmn⟩) ≤ sqNorm z := by
        unfold sqNorm
        have hsub : ∑ l : Fin m, (z ⟨l.val, lt_of_lt_of_le l.isLt hmn⟩) ^ 2
            = ∑ r ∈ Finset.univ.filter (fun r : Fin (n' + 1) => r.val < m), (z r) ^ 2 := by
          symm
          refine Finset.sum_bij (fun r hr => ⟨r.val, (Finset.mem_filter.mp hr).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ h => Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
            (fun l _ => ⟨⟨l.val, lt_of_lt_of_le l.isLt hmn⟩, by simp [l.isLt], Fin.ext rfl⟩)
            (fun _ _ => rfl)
        rw [hsub]
        exact Finset.sum_le_univ_sum_of_nonneg fun r => sq_nonneg (z r)
      exact le_trans h1 (sqNorm_le_prodPoly_two z)
    have hd : sqNorm (ridgeTestVec hmn ε X z) ≤ ε⁻¹ * prodPoly 2 z :=
      le_trans hb (mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr (le_of_lt hε)))
    have h2 := one_le_matProdPoly 2 X
    have h3 := one_le_prodPoly 2 θ
    have h4 : 1 ≤ matProdPoly 2 X * prodPoly 2 θ := by nlinarith
    have h5 : prodPoly 2 z ≤ matProdPoly 2 X * prodPoly 2 θ * prodPoly 2 z := by
      nlinarith [prodPoly_nonneg 2 z]
    have := mul_le_mul_of_nonneg_left h5 (inv_nonneg.mpr (le_of_lt hε))
    linarith
  -- Swap `designE` and `noiseE` (noting `θ` is unused, so `signalE` drops via `piE_const`)
  have hdrop_th : ∀ (g : (Fin (n' + 1) → Fin p → ℝ) → (Fin (n' + 1) → ℝ) → ℝ),
      DataPolyGrowth (n' + 1) p (fun X _ z => g X z) →
      dataE (n' + 1) p (fun X _ z => g X z) =
        noiseE (n' + 1) (fun z => designE (n' + 1) p (fun X => g X z)) := by
    intro g hg
    rcases hg with ⟨hgc, C, d, hC, hbd⟩
    unfold dataE
    have hconst : (fun X => signalE p (fun _ => noiseE (n' + 1) (fun z => g X z)))
        = fun X => noiseE (n' + 1) (fun z => g X z) := by
      ext X; unfold signalE gaussStdE; rw [piE_const isLaw1_g1E]
    rw [hconst]
    have harg : Continuous (fun q : (Fin (n' + 1) → Fin p → ℝ) × (Fin (n' + 1) → ℝ) =>
        (q.1, (0 : Fin p → ℝ), q.2)) :=
      continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
    have hF_cont :
      Continuous (fun q : (Fin (n' + 1) → Fin p → ℝ) × (Fin (n' + 1) → ℝ) => g q.1 q.2) :=
      (hgc.comp harg).congr fun _ => rfl
    exact designE_swap_piE isLaw1_noise1E law1Swap_g1E_noise1E (F := fun q => g q.1 q.2)
      (C := C * prodPoly d (0 : Fin p → ℝ)) (m := d) hF_cont
      (mul_nonneg hC (prodPoly_nonneg d 0)) fun X z => by
        have := hbd X 0 z; linarith
  rw [hdrop_th _ hpg_dot2, hdrop_th _ hpg_d]
  have hpg_d_z :
    PolyGrowth (n' + 1) (fun z => designE (n' + 1) p (fun X => sqNorm (ridgeTestVec hmn ε X z))) :=
    by
    rcases hpg_d with ⟨hdc, C, d, hC, hbd⟩
    have harg : Continuous (fun q : (Fin (n' + 1) → ℝ) × (Fin (n' + 1) → Fin p → ℝ) =>
        (q.2, (0 : Fin p → ℝ), q.1)) :=
      continuous_snd.prodMk (continuous_const.prodMk continuous_fst)
    have hFc : Continuous (fun q : (Fin (n' + 1) → ℝ) × (Fin (n' + 1) → Fin p → ℝ) =>
        sqNorm (ridgeTestVec hmn ε q.2 q.1)) := (hdc.comp harg).congr fun _ => rfl
    have hG := continuous_designE_param (p := p) (n := n' + 1)
      (F := fun q : (Fin (n' + 1) → ℝ) × (Fin (n' + 1) → Fin p → ℝ) =>
        sqNorm (ridgeTestVec hmn ε q.2 q.1))
      (B := fun z => C * prodPoly d (0 : Fin p → ℝ) * prodPoly d z) (m := d)
      hFc
      (continuous_const.mul (continuous_prodPoly d))
      (fun z => mul_nonneg (mul_nonneg hC (prodPoly_nonneg d 0)) (prodPoly_nonneg d z))
      fun z X => by have := hbd X 0 z; linarith
    have hM1_nn : 0 ≤ g1E (fun t => (1 + |t|) ^ d) :=
      g1E_nonneg (polyGrowth1_pow (polyGrowth1_add (polyGrowth1_const 1) polyGrowth1_abs) d)
        (fun _ => by positivity)
    have hK_nn : 0 ≤
      ((g1E (fun t => (1 + |t|) ^ d) * (1 + |(Real.sqrt (p : ℝ))⁻¹|) ^ d) ^ p) ^ (n' + 1) :=
      pow_nonneg (pow_nonneg (mul_nonneg hM1_nn (by positivity)) p) (n' + 1)
    refine ⟨hG.1,
      ((g1E (fun t => (1 + |t|) ^ d) * (1 + |(Real.sqrt (p : ℝ))⁻¹|) ^ d) ^ p) ^ (n' + 1)
      * (C * prodPoly d (0 : Fin p → ℝ)), d,
      mul_nonneg hK_nn (mul_nonneg hC (prodPoly_nonneg d 0)), fun z => ?_⟩
    have := hG.2 z; linarith
  unfold noiseE
  rw [← piE_const_mul isLaw1_noise1E (p : ℝ)⁻¹ hpg_d_z]
  congr 1; ext z
  -- Now `z` is FIXED! Swap row `i` to row `0`, pull `gaussRowE p` inside, and notice
  -- `ridgeTestVec` is independent of `x`!
  let σ := Equiv.swap (0 : Fin (n' + 1)) i
  have harg_X : Continuous (fun X : Fin (n' + 1) → Fin p → ℝ => (X, (0 : Fin p → ℝ), z)) :=
    continuous_id.prodMk (continuous_const.prodMk continuous_const)
  have hmpg1 : MatPolyGrowth (n' + 1) p (fun X => (dot (X i) (ridgeTestVec hmn ε X z)) ^ 2) := by
    rcases hpg_dot2 with ⟨hc, C, d, hC, hbd⟩
    refine ⟨(hc.comp harg_X).congr fun _ => rfl,
      C * prodPoly d (0 : Fin p → ℝ) * prodPoly d z, d,
      mul_nonneg (mul_nonneg hC (prodPoly_nonneg d 0)) (prodPoly_nonneg d z), fun X => ?_⟩
    have := hbd X 0 z; linarith
  have hmpg2 : MatPolyGrowth (n' + 1) p (fun X => sqNorm (ridgeTestVec hmn ε X z)) := by
    rcases hpg_d with ⟨hc, C, d, hC, hbd⟩
    refine ⟨(hc.comp harg_X).congr fun _ => rfl,
      C * prodPoly d (0 : Fin p → ℝ) * prodPoly d z, d,
      mul_nonneg (mul_nonneg hC (prodPoly_nonneg d 0)) (prodPoly_nonneg d z), fun X => ?_⟩
    have := hbd X 0 z; linarith
  rw [← designE_swap_fin (0 : Fin (n' + 1)) i hmpg1,
    designE_cons_swap (matPolyGrowth_comp_perm σ hmpg1),
      ← designE_swap_fin (0 : Fin (n' + 1)) i hmpg2,
        designE_cons_swap (matPolyGrowth_comp_perm σ hmpg2)]
  have hmpg2_inner :
    MatPolyGrowth n' p (fun X' =>
    gaussRowE p (fun x => sqNorm (ridgeTestVec hmn ε ((Fin.cons x X') ∘ σ) z))) := by
    have hf' := matPolyGrowth_comp_perm σ hmpg2
    rcases hf' with ⟨hc, C, d, hC, hbd⟩
    have harg_cons :
      Continuous (fun q : (Fin n' → Fin p → ℝ) × (Fin p → ℝ) =>
      Fin.cons (α := fun _ => Fin p → ℝ) q.2 q.1) :=
      continuous_fin_cons continuous_snd continuous_fst
    have hFc : Continuous (fun q : (Fin n' → Fin p → ℝ) × (Fin p → ℝ) =>
        sqNorm (ridgeTestVec hmn ε ((Fin.cons q.2 q.1) ∘ σ) z)) :=
      (hc.comp harg_cons).congr fun _ => rfl
    have hG := continuous_gaussRowE_param (p := p)
      (F := fun q : (Fin n' → Fin p → ℝ) × (Fin p → ℝ) =>
        sqNorm (ridgeTestVec hmn ε ((Fin.cons q.2 q.1) ∘ σ) z))
      (B := fun X' => C * matProdPoly d X') (m := d)
      hFc
      (continuous_const.mul (continuous_matProdPoly d))
      (fun X' => mul_nonneg hC (matProdPoly_nonneg d X'))
      fun X' x => by have := hbd (Fin.cons x X'); rw [matProdPoly_cons] at this; linarith
    have hM1_nn : 0 ≤ g1E (fun t => (1 + |t|) ^ d) :=
      g1E_nonneg (polyGrowth1_pow (polyGrowth1_add (polyGrowth1_const 1) polyGrowth1_abs) d)
        (fun _ => by positivity)
    refine ⟨hG.1, (g1E (fun t => (1 + |t|) ^ d) * (1 + |(Real.sqrt (p : ℝ))⁻¹|) ^ d) ^ p * C, d,
      mul_nonneg (pow_nonneg (mul_nonneg hM1_nn (by positivity)) p) hC, fun X' => ?_⟩
    have := hG.2 X'; linarith
  rw [← designE_const_mul (p : ℝ)⁻¹ hmpg2_inner]
  congr 1; ext X'
  -- Key observation: for every `x`, `subRows hmn ((Fin.cons x X') ∘ σ) = subRows hmn ((Fin.cons 0
  -- X') ∘ σ)` because `m ≤ i.1`!
  have hsub_indep : ∀ x : Fin p → ℝ,
      subRows hmn ((Fin.cons x X') ∘ σ) = subRows hmn ((Fin.cons 0 X') ∘ σ) := by
    intro x; ext l c
    dsimp [subRows]
    set lN : Fin (n' + 1) := ⟨l.val, lt_of_lt_of_le l.isLt hmn⟩
    have hlne : lN ≠ i := fun h => by have := congrArg Fin.val h; simp [lN] at this; omega
    have hσ0 : σ lN ≠ 0 := by
      intro h0
      have := congrArg σ h0
      dsimp [σ] at this
      simp only [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
      exact hlne this
    change (Fin.cons (α := fun _ => Fin p → ℝ) x X') (σ lN) c =
      (Fin.cons (α := fun _ => Fin p → ℝ) 0 X') (σ lN) c
    have h1 := Fin.cons_succ (α := fun _ => Fin p → ℝ) x X' ((σ lN).pred hσ0)
    have h2 := Fin.cons_succ (α := fun _ => Fin p → ℝ) 0 X' ((σ lN).pred hσ0)
    rw [Fin.succ_pred (σ lN) hσ0] at h1 h2
    rw [h1, h2]
  have hd_indep : ∀ x : Fin p → ℝ,
      ridgeTestVec hmn ε ((Fin.cons x X') ∘ σ) z = ridgeTestVec hmn ε ((Fin.cons 0 X') ∘ σ) z := by
    intro x; unfold ridgeTestVec; rw [hsub_indep x]
  have hrow_i : ∀ x : Fin p → ℝ, ((Fin.cons x X') ∘ σ) i = x := by
    intro x; dsimp [σ]; simp [Equiv.swap_apply_right]
  set d0 : Fin p → ℝ := ridgeTestVec hmn ε ((Fin.cons 0 X') ∘ σ) z
  have hrew1 :
    (fun x => (dot (((Fin.cons x X') ∘ σ) i) (ridgeTestVec hmn ε ((Fin.cons x X') ∘ σ) z)) ^ 2)
      = fun x => (dot d0 x) ^ 2 := by
    ext x; rw [hrow_i x, hd_indep x, dot_comm]
  have hrew2 : (fun x => sqNorm (ridgeTestVec hmn ε ((Fin.cons x X') ∘ σ) z)) = fun _ =>
    sqNorm d0 := by
    ext x; rw [hd_indep x]
  rw [hrew1, hrew2, gaussRowE_const, gaussRowE_dot d0 (polyGrowth1_pow polyGrowth1_id 2)]
  have hsq_eq : (fun g : ℝ => ((Real.sqrt (p : ℝ))⁻¹ * Real.sqrt (sqNorm d0) * g) ^ 2)
      = fun g => ((p : ℝ)⁻¹ * sqNorm d0) * g ^ 2 := by
    ext g
    rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg p),
      Real.sq_sqrt (sqNorm_nonneg d0)]
  rw [hsq_eq, g1E_const_mul _ (polyGrowth1_pow polyGrowth1_id 2), g1E_sq, mul_one]

/-- Base-learner permutation equivariance: permuting rows `(X, y)` by `σ` maps `baseLearner (I.map
σ⁻¹)` to `baseLearner I`. -/
lemma baseLearner_comp_perm {n p : ℕ} (I : Finset (Fin n)) {lam : ℝ} (hlam : 0 < lam)
    (σ : Equiv.Perm (Fin n)) (X : Fin n → Fin p → ℝ) (y : Fin n → ℝ) :
    baseLearner (I.map σ.symm.toEmbedding) lam (X ∘ σ) (y ∘ σ) = baseLearner I lam X y := by
  have hobj : ∀ b : Fin p →
    ℝ, mEstObj (I.map σ.symm.toEmbedding) lam (X ∘ σ) (y ∘ σ) b = mEstObj I lam X y b := by
    intro b
    unfold mEstObj
    congr 1
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Function.comp]
  have hmin :
    IsMinOn (mEstObj (I.map σ.symm.toEmbedding) lam (X ∘ σ) (y ∘ σ)) Set.univ
    (baseLearner I lam X y) := by
    intro w _
    change mEstObj (I.map σ.symm.toEmbedding) lam (X ∘ σ) (y ∘ σ) (baseLearner I lam X y)
      ≤ mEstObj (I.map σ.symm.toEmbedding) lam (X ∘ σ) (y ∘ σ) w
    rw [hobj, hobj]
    exact baseLearner_isMinOn I hlam X y (Set.mem_univ w)
  exact (existsUnique_mEstMin (I.map σ.symm.toEmbedding) hlam (X ∘ σ) (y ∘ σ)).unique
    (baseLearner_isMinOn _ hlam _ _) hmin

/-- Canonical `k`-subsample `I₀ = {0, 1, ..., k - 1} ⊆ Fin n`. -/
def firstK (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => i.val < k)

lemma card_firstK {n k : ℕ} (hkn : k ≤ n) : (firstK n k).card = k := by
  have hbij : (firstK n k).card = (Finset.univ : Finset (Fin k)).card := by
    refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
      (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hkn⟩, by simp [firstK, j.isLt], Fin.ext rfl⟩)
  simpa using hbij

/-- Cauchy-Schwarz for a finite sum: `(∑ i : Fin m, a i)^2 ≤ m * ∑ i : Fin m, (a i)^2`. -/
lemma sq_sum_fin_le {m : ℕ} (a : Fin m → ℝ) :
    (∑ i : Fin m, a i) ^ 2 ≤ (m : ℝ) * ∑ i : Fin m, (a i) ^ 2 := by
  have hnn : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, (a i - a j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hid : ∑ i : Fin m, ∑ j : Fin m, (a i - a j) ^ 2
      = 2 * ((m : ℝ) * ∑ i : Fin m, (a i) ^ 2 - (∑ i : Fin m, a i) ^ 2) := by
    have hexp : ∀ i : Fin m, ∑ j : Fin m, (a i - a j) ^ 2
        = (m : ℝ) * (a i) ^ 2 - 2 * (a i * ∑ j : Fin m, a j) + ∑ j : Fin m, (a j) ^ 2 := by
      intro i
      have h1 : ∀ j : Fin m, (a i - a j) ^ 2 = (a i) ^ 2 - 2 * (a i * a j) + (a j) ^ 2 :=
        fun j => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl fun i _ => hexp i]
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  linarith

lemma sqNorm_subNoise_le_prodPoly_two {n m : ℕ} (hmn : m ≤ n) (z : Fin n → ℝ) :
    sqNorm (fun i : Fin m => z ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩) ≤ prodPoly 2 z := by
  have hsub : ∑ i : Fin m, (z ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩) ^ 2
      = ∑ l ∈ Finset.univ.filter (fun l : Fin n => l.val < m), (z l) ^ 2 := by
    symm
    refine Finset.sum_bij (fun l hl => ⟨l.val, (Finset.mem_filter.mp hl).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
      (fun i _ => ⟨⟨i.val, lt_of_lt_of_le i.isLt hmn⟩, by simp [i.isLt], Fin.ext rfl⟩)
      (fun _ _ => rfl)
  exact le_trans (by
    unfold sqNorm; rw [hsub]; exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _)
    (sqNorm_le_prodPoly_two z)

lemma prodPoly_le_data_prod {n p : ℕ} (d : ℕ) (X : Fin n → Fin p → ℝ) (θ : Fin p → ℝ) (z : Fin n →
  ℝ) :
    prodPoly d z ≤ matProdPoly d X * prodPoly d θ * prodPoly d z := by
  have h1 : 1 ≤ matProdPoly d X * prodPoly d θ := by
    have hX := one_le_matProdPoly d X; have ht := one_le_prodPoly d θ; nlinarith
  have h2 := mul_le_mul_of_nonneg_right h1 (prodPoly_nonneg d z)
  rwa [one_mul] at h2

lemma dataPolyGrowth_abs_noise_coord {n p : ℕ} (i : Fin n) :
    DataPolyGrowth n p (fun _ _ z => |z i|) := by
  refine ⟨continuous_abs.comp ((continuous_apply i).comp (continuous_snd.comp continuous_snd)), 1,
    1, zero_le_one,
    fun X θ z => ?_⟩
  rw [abs_abs, one_mul]
  exact le_trans (abs_apply_le_prodPoly_one z i) (prodPoly_le_data_prod 1 X θ z)

lemma dataPolyGrowth_ridgeTestVec_sqNorm {n m p : ℕ} (hmn : m ≤ n) {ε : ℝ} (hε : 0 < ε) :
    DataPolyGrowth n p (fun X _ z => sqNorm (ridgeTestVec hmn ε X z)) := by
  refine ⟨continuous_sqNorm.comp (continuous_ridgeTestVec hmn hε), ε⁻¹, 2, by positivity,
    fun X θ z => ?_⟩
  rw [abs_of_nonneg (sqNorm_nonneg _)]
  have hb : sqNorm (ridgeTestVec hmn ε X z) ≤
    ε⁻¹ * sqNorm (fun l : Fin m => z ⟨l.val, lt_of_lt_of_le l.isLt hmn⟩) :=
    (gramEps_inv_bounds hε (subRows hmn X) (fun l : Fin m =>
      z ⟨l.val, lt_of_lt_of_le l.isLt hmn⟩)).2.2.1
  have h1 :=
    le_trans hb
    (mul_le_mul_of_nonneg_left (sqNorm_subNoise_le_prodPoly_two hmn z)
    (inv_nonneg.mpr (le_of_lt hε)))
  have h2 :=
    mul_le_mul_of_nonneg_left (prodPoly_le_data_prod 2 X θ z) (inv_nonneg.mpr (le_of_lt hε))
  calc
    sqNorm (ridgeTestVec hmn ε X z) ≤ ε⁻¹ * (matProdPoly 2 X * prodPoly 2 θ * prodPoly 2 z) :=
      le_trans h1 h2
    _ = ε⁻¹ * matProdPoly 2 X * prodPoly 2 θ * prodPoly 2 z := by ring

lemma dataPolyGrowth_ridgeTestVec_resSq {n m p : ℕ} (hmn : m ≤ n) {ε : ℝ} (hε : 0 < ε) :
    DataPolyGrowth n p (fun X _ z => ∑ i : Fin m, (z ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩
      - dot (X ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩) (ridgeTestVec hmn ε X z)) ^ 2) := by
  have hcont : Continuous (fun q : (Fin n → Fin p → ℝ) × (Fin p → ℝ) × (Fin n → ℝ) =>
      ∑ i : Fin m, (q.2.2 ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩
        - dot (q.1 ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩) (ridgeTestVec hmn ε q.1 q.2.2)) ^ 2) := by
    refine continuous_finsetSum _ fun i _ => Continuous.pow ?_ 2
    have hdot : Continuous (fun q : (Fin n → Fin p → ℝ) × (Fin p → ℝ) × (Fin n → ℝ) =>
        dot (q.1 ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩) (ridgeTestVec hmn ε q.1 q.2.2)) :=
      continuous_dot.comp (((continuous_apply (⟨i.val, lt_of_lt_of_le i.isLt hmn⟩ :
        Fin n)).comp continuous_fst).prodMk
        (continuous_ridgeTestVec hmn hε))
    exact ((continuous_apply (⟨i.val, lt_of_lt_of_le i.isLt hmn⟩ :
      Fin n)).comp (continuous_snd.comp continuous_snd)).sub hdot
  refine ⟨hcont, 1, 2, zero_le_one, fun X θ z => ?_⟩
  rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _), one_mul]
  have hb :=
    gramEps_inv_bounds hε (subRows hmn X) (fun i : Fin m => z ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩)
  have hvec : (∑ i : Fin m, (z ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩
        - dot (X ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩) (ridgeTestVec hmn ε X z)) ^ 2)
      = ε ^ 2 *
        sqNorm ((gramEps ε (subRows hmn X))⁻¹.mulVec (fun i : Fin m =>
        z ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩)) := by
    change sqNorm (fun i : Fin m => z ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩
        - dot (X ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩) (ridgeTestVec hmn ε X z)) = _
    have h1 : (fun i : Fin m => z ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩
          - dot (X ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩) (ridgeTestVec hmn ε X z))
        = (fun i : Fin m => z ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩) -
          (subRows hmn X).mulVec (ridgeTestVec hmn ε X z) := by
      ext i; rfl
    rw [h1]; unfold ridgeTestVec; rw [hb.2.2.2, sqNorm_smul]
  dsimp only
  rw [hvec]
  have h1 := mul_le_mul_of_nonneg_left hb.2.1 (sq_nonneg ε)
  have hcancel : ε ^ 2 * (ε⁻¹ ^ 2 * sqNorm (fun i : Fin m => z ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩))
      = sqNorm (fun i : Fin m => z ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩) := by field_simp [hε.ne']
  rw [hcancel] at h1
  exact le_trans (le_trans h1 (sqNorm_subNoise_le_prodPoly_two hmn z))
    (prodPoly_le_data_prod 2 X θ z)

lemma dataPolyGrowth_ridgeTestVec_fIn {n m p : ℕ} (hmn : m ≤ n) {ε : ℝ} (hε : 0 < ε) :
    DataPolyGrowth n p (fun X _ z => ∑ i : Fin m,
      |z ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩ -
        dot (X ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩) (ridgeTestVec hmn ε X z)|) := by
  have hcont : Continuous (fun q : (Fin n → Fin p → ℝ) × (Fin p → ℝ) × (Fin n → ℝ) =>
      ∑ i : Fin m, |q.2.2 ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩
        - dot (q.1 ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩) (ridgeTestVec hmn ε q.1 q.2.2)|) := by
    refine continuous_finsetSum _ fun i _ => continuous_abs.comp ?_
    have hdot : Continuous (fun q : (Fin n → Fin p → ℝ) × (Fin p → ℝ) × (Fin n → ℝ) =>
        dot (q.1 ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩) (ridgeTestVec hmn ε q.1 q.2.2)) :=
      continuous_dot.comp (((continuous_apply (⟨i.val, lt_of_lt_of_le i.isLt hmn⟩ :
        Fin n)).comp continuous_fst).prodMk
        (continuous_ridgeTestVec hmn hε))
    exact ((continuous_apply (⟨i.val, lt_of_lt_of_le i.isLt hmn⟩ :
      Fin n)).comp (continuous_snd.comp continuous_snd)).sub hdot
  refine ⟨hcont, (m : ℝ) + 1, 2, by positivity, fun X θ z => ?_⟩
  rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
  let s : ℝ := ∑ i : Fin m, |z ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩
      - dot (X ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩) (ridgeTestVec hmn ε X z)|
  have hs_nn : 0 ≤ s := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hcs : s ^ 2 ≤ (m : ℝ) * ∑ i : Fin m, (z ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩
      - dot (X ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩) (ridgeTestVec hmn ε X z)) ^ 2 := by
    have h1 := sq_sum_fin_le (fun i : Fin m => |z ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩
      - dot (X ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩) (ridgeTestVec hmn ε X z)|)
    simpa [s, sq_abs] using h1
  have hres_le : ∑ i : Fin m, (z ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩
      - dot (X ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩) (ridgeTestVec hmn ε X z)) ^ 2
      ≤ matProdPoly 2 X * prodPoly 2 θ * prodPoly 2 z := by
    have hb :=
      gramEps_inv_bounds hε (subRows hmn X) (fun i : Fin m => z ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩)
    have hvec : (∑ i : Fin m, (z ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩
          - dot (X ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩) (ridgeTestVec hmn ε X z)) ^ 2)
        = ε ^ 2 *
          sqNorm ((gramEps ε (subRows hmn X))⁻¹.mulVec (fun i : Fin m =>
          z ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩)) := by
      change sqNorm (fun i : Fin m => z ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩
          - dot (X ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩) (ridgeTestVec hmn ε X z)) = _
      have h1 : (fun i : Fin m => z ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩
            - dot (X ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩) (ridgeTestVec hmn ε X z))
          = (fun i : Fin m => z ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩) -
            (subRows hmn X).mulVec (ridgeTestVec hmn ε X z) := by
        ext i; rfl
      rw [h1]; unfold ridgeTestVec; rw [hb.2.2.2, sqNorm_smul]
    rw [hvec]
    have h1 := mul_le_mul_of_nonneg_left hb.2.1 (sq_nonneg ε)
    have hcancel : ε ^ 2 *
      (ε⁻¹ ^ 2 * sqNorm (fun i : Fin m => z ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩))
        = sqNorm (fun i : Fin m => z ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩) := by field_simp [hε.ne']
    rw [hcancel] at h1
    exact le_trans (le_trans h1 (sqNorm_subNoise_le_prodPoly_two hmn z))
      (prodPoly_le_data_prod 2 X θ z)
  set P : ℝ := matProdPoly 2 X * prodPoly 2 θ * prodPoly 2 z
  have hP1 : 1 ≤ P := by
    have h1 := one_le_matProdPoly 2 X; have h2 := one_le_prodPoly 2 θ; have h3 :=
      one_le_prodPoly 2 z
    have h12 : 1 ≤ matProdPoly 2 X * prodPoly 2 θ := by nlinarith
    nlinarith
  have hsq : s ^ 2 ≤ (((m : ℝ) + 1) * P) ^ 2 := by
    have h1 : s ^ 2 ≤ (m : ℝ) * P :=
      le_trans hcs (mul_le_mul_of_nonneg_left hres_le (Nat.cast_nonneg m))
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith
  have hR_nn : 0 ≤ ((m : ℝ) + 1) * P := by positivity
  have hs_le : s ≤ ((m : ℝ) + 1) * P := by nlinarith
  calc
    s ≤ ((m : ℝ) + 1) * P := hs_le
    _ = ((m : ℝ) + 1) * matProdPoly 2 X * prodPoly 2 θ * prodPoly 2 z := by dsimp [P]; ring


end SolveAll.SubaggingOptimalSubsampleSize
end

end

end Papers.subagging_optimal_k
