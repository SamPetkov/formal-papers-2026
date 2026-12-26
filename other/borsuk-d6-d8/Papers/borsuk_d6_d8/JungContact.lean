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

public import Papers.borsuk_d6_d8.MainTheorems
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Unconditional Borsuk Upper Bounds `b(8) ≤ 79` and `b(6) ≤ 27`

Completely self-contained formalization (zero Hahn–Banach, zero external
`Convex`/`LinearAlgebra` imports) of:
1. Elementary Gaussian-elimination linear dependence of `n + 1` vectors in `ℝ^n`.
2. Carathéodory drop-one-point lemma reducing any convex combination of `d + 2` points
   in `ℝ^d` to `d + 1`.
3. Existence of a minimum enclosing ball `B(c*, r)` for the closure of any diameter-`≤ 1`
   set `K ⊂ ℝ^d`,
   and existence of a `ContactSystem d (d + 1) r` with `w i0 ≥ 1/(d + 1)` and `u i0 = r e_d`
   (aligned via an explicit algebraic Householder reflection).
4. **Unconditional Theorems**:
   - `borsuk_eight_unconditional`: ANY `K : Set (Fin 8 → ℝ)` of squared diameter `≤ 1`
     is covered by `79` subsets each of squared diameter `≤ 9999/10000 < 1`.
   - `borsuk_six_unconditional`: ANY `K : Set (Fin 6 → ℝ)` of squared diameter `≤ 1`
     is covered by `27` subsets each of squared diameter `≤ 9999/10000 < 1`.
-/

namespace Papers.borsuk_d6_d8

@[expose] public section

namespace BorsukCov

open Finset BigOperators

/-! ### Part 1: Elementary Linear Dependence & Carathéodory Drop-One-Point -/

/-- Any `n + 1` vectors in `ℝ^n` are linearly dependent (pure Gaussian elimination on `Fin`). -/
lemma exists_nontrivial_linear_dep :
    ∀ (n : ℕ) (v : Fin (n + 1) → Fin n → ℝ),
      ∃ c : Fin (n + 1) → ℝ, (∃ i, c i ≠ 0) ∧ ∀ k : Fin n, ∑ i : Fin (n + 1), c i * v i k = 0
  | 0, _ => ⟨fun _ => 1, ⟨0, one_ne_zero⟩, fun k => Fin.elim0 k⟩
  | n + 1, v => by
    by_cases hall : ∀ i : Fin (n + 2), v i (Fin.last n) = 0
    · let v' : Fin (n + 1) → Fin n → ℝ := fun i k => v i.castSucc k.castSucc
      obtain ⟨c', ⟨i0, hi0⟩, hc'⟩ := exists_nontrivial_linear_dep n v'
      let c : Fin (n + 2) → ℝ := Fin.lastCases 0 c'
      refine ⟨c, ⟨i0.castSucc, by simpa [c] using hi0⟩, fun k => ?_⟩
      refine Fin.lastCases ?_ (fun k' => ?_) k
      · refine Finset.sum_eq_zero fun i _ => ?_
        rw [hall i, mul_zero]
      · rw [Fin.sum_univ_castSucc]
        simp only [c, Fin.lastCases_last, Fin.lastCases_castSucc, zero_mul, add_zero]
        exact hc' k'
    · push Not at hall
      obtain ⟨j, hj⟩ := hall
      let v' : Fin (n + 1) → Fin n → ℝ := fun l k =>
        v (j.succAbove l) k.castSucc -
          (v (j.succAbove l) (Fin.last n) / v j (Fin.last n)) * v j k.castSucc
      obtain ⟨c', ⟨l0, hl0⟩, hc'⟩ := exists_nontrivial_linear_dep n v'
      let c0 : ℝ := -(∑ l : Fin (n + 1), c' l * v (j.succAbove l) (Fin.last n)) / v j (Fin.last n)
      let c : Fin (n + 2) → ℝ := j.insertNth c0 c'
      refine ⟨c, ⟨j.succAbove l0, by simpa [c] using hl0⟩, fun k => ?_⟩
      rw [Fin.sum_univ_succAbove _ j]
      simp only [c, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      refine Fin.lastCases ?_ (fun k' => ?_) k
      · simp only [c0]; field_simp [hj]; ring
      · have h0 := hc' k'
        simp only [v', mul_sub, Finset.sum_sub_distrib] at h0
        have hfactor : ∑ l : Fin (n + 1),
            c' l * ((v (j.succAbove l) (Fin.last n) / v j (Fin.last n)) * v j k'.castSucc) =
            -c0 * v j k'.castSucc := by
          simp only [c0]
          have h1 : ∀ l : Fin (n + 1),
              c' l * ((v (j.succAbove l) (Fin.last n) / v j (Fin.last n)) * v j k'.castSucc) =
              (c' l * v (j.succAbove l) (Fin.last n)) * (v j k'.castSucc / v j (Fin.last n)) := by
            intro l; ring
          simp_rw [h1, ← Finset.sum_mul]
          field_simp [hj]
        linarith

/-- **Carathéodory Drop-One-Point Lemma**:
    Any convex combination of `d + 2` points in `S ⊆ ℝ^d` equals a convex combination of
    `d + 1` points in `S`. -/
lemma caratheodory_drop {d : ℕ} (S : Set (Fin d → ℝ))
    (w : Fin (d + 2) → ℝ) (u : Fin (d + 2) → Fin d → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i : Fin (d + 2), w i = 1) (hu : ∀ i, u i ∈ S) :
    ∃ (w' : Fin (d + 1) → ℝ) (u' : Fin (d + 1) → Fin d → ℝ),
      (∀ i, 0 ≤ w' i) ∧ (∑ i : Fin (d + 1), w' i = 1) ∧ (∀ i, u' i ∈ S) ∧
      ∀ k : Fin d, ∑ i : Fin (d + 1), w' i * u' i k = ∑ i : Fin (d + 2), w i * u i k := by
  let v : Fin (d + 2) → Fin (d + 1) → ℝ := fun i => Fin.snoc (u i) 1
  obtain ⟨c, ⟨i_nz, hi_nz⟩, hc⟩ := exists_nontrivial_linear_dep (d + 1) v
  have hc_sum : ∑ i : Fin (d + 2), c i = 0 := by
    have h := hc (Fin.last d)
    simpa [v, Fin.snoc_last] using h
  have hc_vec : ∀ k : Fin d, ∑ i : Fin (d + 2), c i * u i k = 0 := by
    intro k
    have h := hc k.castSucc
    simpa [v, Fin.snoc_castSucc] using h
  -- There exists at least one `i` with `0 < c i` (since `∑ c i = 0` and some `c i_nz ≠ 0`).
  have hpos_ex : ∃ i : Fin (d + 2), 0 < c i := by
    by_contra hall
    push Not at hall
    have hneg_zero : ∀ i : Fin (d + 2), c i = 0 := by
      intro i
      by_contra hne
      have hlt : c i < 0 := lt_of_le_of_ne (hall i) hne
      have hrest : ∑ j ∈ Finset.univ.erase i, c j ≤ 0 :=
        Finset.sum_nonpos fun j _ => hall j
      have hsplit := Finset.add_sum_erase Finset.univ c (Finset.mem_univ i)
      linarith
    exact hi_nz (hneg_zero i_nz)
  let P : Finset (Fin (d + 2)) := Finset.univ.filter (fun i => 0 < c i)
  have hP_ne : P.Nonempty := by
    obtain ⟨i, hi⟩ := hpos_ex
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  obtain ⟨j, hj_mem, hj_min⟩ := Finset.exists_min_image P (fun i => w i / c i) hP_ne
  have hcj_pos : 0 < c j := (Finset.mem_filter.mp hj_mem).2
  set t : ℝ := w j / c j
  have ht_nonneg : 0 ≤ t := div_nonneg (hw0 j) (le_of_lt hcj_pos)
  let w_new : Fin (d + 2) → ℝ := fun i => w i - t * c i
  have hw_new_j : w_new j = 0 := by
    simp only [w_new, t]; field_simp [ne_of_gt hcj_pos]; ring
  have hw_new_nonneg : ∀ i : Fin (d + 2), 0 ≤ w_new i := by
    intro i
    simp only [w_new]
    by_cases hci : 0 < c i
    · have hiP : i ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩
      have hle : t ≤ w i / c i := hj_min i hiP
      have hmul : t * c i ≤ w i := (le_div_iff₀ hci).mp hle
      linarith
    · push Not at hci
      have : t * c i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_nonneg hci
      linarith [hw0 i]
  have hw_new_sum : ∑ i : Fin (d + 2), w_new i = 1 := by
    simp only [w_new, Finset.sum_sub_distrib, ← Finset.mul_sum, hw1, hc_sum, mul_zero, sub_zero]
  have hw_new_vec : ∀ k : Fin d,
      ∑ i : Fin (d + 2), w_new i * u i k = ∑ i : Fin (d + 2), w i * u i k := by
    intro k
    have hsub : ∀ i : Fin (d + 2), w_new i * u i k = w i * u i k - t * (c i * u i k) := by
      intro i; simp only [w_new]; ring
    simp_rw [hsub, Finset.sum_sub_distrib, ← Finset.mul_sum, hc_vec k, mul_zero, sub_zero]
  refine ⟨fun l => w_new (j.succAbove l), fun l => u (j.succAbove l),
    fun l => hw_new_nonneg (j.succAbove l), ?_, fun l => hu (j.succAbove l), fun k => ?_⟩
  · have := Fin.sum_univ_succAbove w_new j
    rw [hw_new_j, zero_add] at this
    linarith
  · have := Fin.sum_univ_succAbove (fun i => w_new i * u i k) j
    rw [hw_new_j, zero_mul, zero_add] at this
    rw [← this, hw_new_vec k]

/-! ### Part 2: Algebraic Householder Reflection -/

/-- Elementary Householder reflection across the hyperplane orthogonal to `a`
    (identity if `a = 0`). -/
noncomputable def householder {d : ℕ} (a x : Fin d → ℝ) : Fin d → ℝ :=
  if normSq a = 0 then x else fun k => x k - (2 * dot a x / normSq a) * a k

lemma householder_dot {d : ℕ} (a x y : Fin d → ℝ) :
    dot (householder a x) (householder a y) = dot x y := by
  unfold householder
  split_ifs with ha
  · rfl
  · set α := 2 * dot a x / normSq a
    set β := 2 * dot a y / normSq a
    have hexp : ∀ k : Fin d, (x k - α * a k) * (y k - β * a k) =
        x k * y k - α * (a k * y k) - β * (a k * x k) + (α * β) * (a k) ^ 2 := by
      intro k; ring
    have hsum : dot (fun k => x k - α * a k) (fun k => y k - β * a k) =
        dot x y - α * dot a y - β * dot a x + α * β * normSq a := by
      simp only [dot, normSq]
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsum]
    simp only [α, β]
    field_simp [ha]
    ring

lemma householder_normSq {d : ℕ} (a x : Fin d → ℝ) :
    normSq (householder a x) = normSq x := by
  rw [← dot_self, ← dot_self, householder_dot]

lemma householder_sub {d : ℕ} (a x y : Fin d → ℝ) :
    householder a (fun k => x k - y k) = fun k => householder a x k - householder a y k := by
  unfold householder
  split_ifs with ha
  · rfl
  · funext k
    have hdot : dot a (fun l => x l - y l) = dot a x - dot a y := by
      simp only [dot, mul_sub, Finset.sum_sub_distrib]
    rw [hdot]; ring

lemma householder_sum {d m : ℕ} (a : Fin d → ℝ) (w : Fin m → ℝ) (u : Fin m → Fin d → ℝ) :
    ∀ k : Fin d, ∑ i : Fin m, w i * householder a (u i) k =
      householder a (fun l => ∑ i : Fin m, w i * u i l) k := by
  intro k
  unfold householder
  split_ifs with ha
  · rfl
  · have hdot : dot a (fun l => ∑ i : Fin m, w i * u i l) = ∑ i : Fin m, w i * dot a (u i) := by
      simp only [dot, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hdot]
    have hterm : ∀ i : Fin m, w i * (u i k - (2 * dot a (u i) / normSq a) * a k) =
        w i * u i k - (w i * dot a (u i)) * (2 * a k / normSq a) := by
      intro i; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
    field_simp [ha]

lemma householder_map_equal_norm {d : ℕ} (u0 e : Fin d → ℝ) (hnorm : normSq u0 = normSq e) :
    householder (fun k => u0 k - e k) u0 = e := by
  set a : Fin d → ℝ := fun k => u0 k - e k
  unfold householder
  split_ifs with ha
  · funext k
    have hsq : (u0 k - e k) ^ 2 = 0 := by
      have hle : (u0 k - e k) ^ 2 ≤ normSq a :=
        Finset.single_le_sum (f := fun l => (a l) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
      have hnn : 0 ≤ (u0 k - e k) ^ 2 := sq_nonneg _
      linarith
    have := sq_eq_zero_iff.mp hsq
    linarith
  · have h2dot : 2 * dot a u0 = normSq a := by
      have h1 : dot a u0 = normSq u0 - dot e u0 := by
        simp only [dot, normSq, a, sub_mul, Finset.sum_sub_distrib, sq]
      have h2 : normSq a = normSq u0 + normSq e - 2 * dot u0 e := normSq_sub u0 e
      rw [dot_comm u0 e] at h2
      linarith
    funext k
    rw [h2dot, div_self ha, one_mul]
    simp only [a]; ring

/-! ### Part 3: Continuity & Compactness Helpers on `Fin d → ℝ` -/

lemma continuous_normSq {d : ℕ} : Continuous (normSq (d := d)) := by
  unfold normSq
  exact continuous_finsetSum Finset.univ fun k _ => (continuous_apply k).pow 2

lemma continuous_dot_left {d : ℕ} (v : Fin d → ℝ) : Continuous (fun x : Fin d → ℝ => dot v x) := by
  unfold dot
  exact continuous_finsetSum Finset.univ fun k _ => continuous_const.mul (continuous_apply k)

lemma dist_le_of_normSq_le {d : ℕ} {x y : Fin d → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h : normSq (fun k => x k - y k) ≤ M ^ 2) : dist x y ≤ M := by
  rw [dist_pi_le_iff hM]
  intro k
  rw [Real.dist_eq]
  have h1 : (x k - y k) ^ 2 ≤ normSq (fun l => x l - y l) :=
    Finset.single_le_sum (f := fun l => (x l - y l) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  have h2 : (x k - y k) ^ 2 ≤ M ^ 2 := h1.trans h
  exact abs_le_of_sq_le_sq h2 hM

lemma normSq_le_card_mul_dist_sq {d : ℕ} (x y : Fin d → ℝ) :
    normSq (fun k => x k - y k) ≤ (d : ℝ) * (dist x y) ^ 2 := by
  calc normSq (fun k => x k - y k)
      = ∑ k : Fin d, (x k - y k) ^ 2 := rfl
    _ ≤ ∑ _k : Fin d, (dist x y) ^ 2 := by
        refine Finset.sum_le_sum fun k _ => ?_
        have h := dist_le_pi_dist x y k
        rw [Real.dist_eq] at h
        have hsq : |x k - y k| ^ 2 ≤ (dist x y) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
        simpa [sq_abs] using hsq
    _ = (d : ℝ) * (dist x y) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ### Part 4: Minimum Enclosing Ball & Contact System Existence -/

/-- Step A: Existence of a compact closure `K' = closure K` and a global minimum enclosing ball
    `B(c*, r)` for any nonempty diameter-`≤ 1` set `K ⊆ ℝ^d` (`d > 0`). -/
lemma exists_min_enclosing_ball {d : ℕ} (hd : 0 < d)
    (K : Set (Fin d → ℝ)) (hK_ne : K.Nonempty)
    (hK_diam : ∀ x ∈ K, ∀ y ∈ K, normSq (fun i => x i - y i) ≤ 1) :
    ∃ (cstar : Fin d → ℝ) (r : ℝ),
      IsCompact (closure K) ∧
      (∀ x ∈ closure K, ∀ y ∈ closure K, normSq (fun i => x i - y i) ≤ 1) ∧
      0 ≤ r ∧ r ^ 2 ≤ 1 ∧
      (∀ x ∈ closure K, normSq (fun i => x i - cstar i) ≤ r ^ 2) ∧
      (∃ x ∈ closure K, normSq (fun i => x i - cstar i) = r ^ 2) ∧
      (∀ c : Fin d → ℝ, ∃ x ∈ closure K, r ^ 2 ≤ normSq (fun i => x i - c i)) := by
  obtain ⟨x0, hx0⟩ := hK_ne
  let K' : Set (Fin d → ℝ) := closure K
  have hK'_ne : K'.Nonempty := ⟨x0, subset_closure hx0⟩
  have hK_sub : K ⊆ Metric.closedBall x0 1 := fun x hx => by
    rw [Metric.mem_closedBall]
    exact dist_le_of_normSq_le (by norm_num) (by simpa using hK_diam x hx x0 hx0)
  have hK'_sub : K' ⊆ Metric.closedBall x0 1 := closure_minimal hK_sub Metric.isClosed_closedBall
  have hK'_comp : IsCompact K' :=
    (isCompact_closedBall x0 1).of_isClosed_subset isClosed_closure hK'_sub
  have hK'_diam : ∀ x ∈ K', ∀ y ∈ K', normSq (fun i => x i - y i) ≤ 1 := by
    let P : Set ((Fin d → ℝ) × (Fin d → ℝ)) := {p | normSq (fun i => p.1 i - p.2 i) ≤ 1}
    have hP_closed : IsClosed P := by
      have hcont : Continuous
          (fun p : (Fin d → ℝ) × (Fin d → ℝ) => normSq (fun i => p.1 i - p.2 i)) :=
        continuous_normSq.comp (continuous_pi fun i =>
          ((continuous_apply i).comp continuous_fst).sub
            ((continuous_apply i).comp continuous_snd))
      exact isClosed_le hcont continuous_const
    have hsub : K ×ˢ K ⊆ P := fun p hp => hK_diam p.1 hp.1 p.2 hp.2
    have hclos : closure (K ×ˢ K) ⊆ P := closure_minimal hsub hP_closed
    rw [closure_prod_eq] at hclos
    exact fun x hx y hy => hclos (show (x, y) ∈ K' ×ˢ K' from ⟨hx, hy⟩)
  let R2 : (Fin d → ℝ) → ℝ := fun c => sSup ((fun x => normSq (fun i => x i - c i)) '' K')
  have hR2_attains : ∀ c : Fin d → ℝ,
      (∀ x ∈ K', normSq (fun i => x i - c i) ≤ R2 c) ∧
      (∃ x ∈ K', normSq (fun i => x i - c i) = R2 c) := by
    intro c
    have hcont : Continuous (fun x : Fin d → ℝ => normSq (fun i => x i - c i)) :=
      continuous_normSq.comp (continuous_pi fun i => (continuous_apply i).sub continuous_const)
    obtain ⟨xm, hxm, hmax⟩ := hK'_comp.exists_isMaxOn hK'_ne hcont.continuousOn
    have hbdd : BddAbove ((fun x => normSq (fun i => x i - c i)) '' K') :=
      ⟨normSq (fun i => xm i - c i), by rintro _ ⟨x, hx, rfl⟩; exact hmax hx⟩
    have hle : ∀ x ∈ K', normSq (fun i => x i - c i) ≤ R2 c := fun x hx =>
      le_csSup hbdd ⟨x, hx, rfl⟩
    have hge : R2 c ≤ normSq (fun i => xm i - c i) :=
      csSup_le (hK'_ne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hmax hx)
    have heq : normSq (fun i => xm i - c i) = R2 c := le_antisymm (hle xm hxm) hge
    exact ⟨hle, xm, hxm, heq⟩
  have hR2_cont : Continuous R2 := by
    rw [Metric.continuous_iff]
    intro c ε hε
    set M : ℝ := 2 * (d : ℝ) * (dist c x0 + 2) + (d : ℝ)
    have hM_pos : 0 < M := by
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
      have hdist0 : 0 ≤ dist c x0 := dist_nonneg
      have hmul : 0 ≤ 2 * (d : ℝ) * (dist c x0 + 2) := by positivity
      simp only [M]; linarith
    refine ⟨min 1 (ε / (M + 1)), lt_min one_pos (div_pos hε (by linarith)), fun c' hc' => ?_⟩
    have hdist_lt1 : dist c' c < 1 := lt_of_lt_of_le hc' (min_le_left _ _)
    have hdist_lt_eps : dist c' c < ε / (M + 1) := lt_of_lt_of_le hc' (min_le_right _ _)
    have hdiff_pt : ∀ x ∈ K',
        |normSq (fun i => x i - c' i) - normSq (fun i => x i - c i)| ≤ M * dist c' c := by
      intro x hx
      have hxc : dist x c ≤ dist c x0 + 1 := by
        calc dist x c ≤ dist x x0 + dist x0 c := dist_triangle x x0 c
          _ ≤ 1 + dist c x0 := by
              rw [dist_comm x0 c]; linarith [Metric.mem_closedBall.mp (hK'_sub hx)]
          _ = dist c x0 + 1 := by ring
      have hdiff_eq : normSq (fun i => x i - c' i) - normSq (fun i => x i - c i) =
          ∑ i : Fin d, (2 * (x i - c i) * (c i - c' i) + (c i - c' i) ^ 2) := by
        simp only [normSq, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hdiff_eq]
      calc |∑ i : Fin d, (2 * (x i - c i) * (c i - c' i) + (c i - c' i) ^ 2)|
          ≤ ∑ i : Fin d, |2 * (x i - c i) * (c i - c' i) + (c i - c' i) ^ 2| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin d, (2 * (dist c x0 + 2) * dist c' c + dist c' c) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h1 : |x i - c i| ≤ dist c x0 + 1 := by
              have := dist_le_pi_dist x c i; rw [Real.dist_eq] at this; linarith
            have h2 : |c i - c' i| ≤ dist c' c := by
              have := dist_le_pi_dist c' c i; rw [Real.dist_eq, abs_sub_comm] at this; exact this
            have h3 : (c i - c' i) ^ 2 ≤ dist c' c := by
              have hsq : |c i - c' i| ^ 2 ≤ (dist c' c) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
              rw [sq_abs] at hsq
              have hle1 : (dist c' c) ^ 2 ≤ dist c' c := by
                have := mul_le_mul_of_nonneg_left (le_of_lt hdist_lt1)
                  (dist_nonneg (x := c') (y := c))
                simpa [sq] using this
              linarith
            have h4 : |x i - c i| * |c i - c' i| ≤ (dist c x0 + 1) * dist c' c :=
              mul_le_mul h1 h2 (abs_nonneg _) (by linarith [dist_nonneg (x := c) (y := x0)])
            have h5 : (dist c x0 + 1) * dist c' c ≤ (dist c x0 + 2) * dist c' c :=
              mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
            calc |2 * (x i - c i) * (c i - c' i) + (c i - c' i) ^ 2|
                ≤ |2 * (x i - c i) * (c i - c' i)| + |(c i - c' i) ^ 2| := abs_add_le _ _
              _ = 2 * |x i - c i| * |c i - c' i| + (c i - c' i) ^ 2 := by
                  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
                    abs_of_nonneg (sq_nonneg (c i - c' i))]
              _ ≤ 2 * (dist c x0 + 2) * dist c' c + dist c' c := by linarith
        _ = M * dist c' c := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            simp only [M]; ring
    obtain ⟨x1, hx1, hx1_eq⟩ := (hR2_attains c').2
    obtain ⟨x2, hx2, hx2_eq⟩ := (hR2_attains c).2
    have hupper : R2 c' - R2 c ≤ M * dist c' c := by
      have h1 := (hR2_attains c).1 x1 hx1
      have h2 := (abs_le.mp (hdiff_pt x1 hx1)).2
      linarith
    have hlower : R2 c - R2 c' ≤ M * dist c' c := by
      have h1 := (hR2_attains c').1 x2 hx2
      have h2 := (abs_le.mp (hdiff_pt x2 hx2)).1
      linarith
    rw [Real.dist_eq, abs_lt]
    have hbound : M * dist c' c < ε := by
      have h1 : dist c' c * (M + 1) < ε := (lt_div_iff₀ (by linarith)).mp hdist_lt_eps
      have h2 : M * dist c' c ≤ dist c' c * (M + 1) := by linarith [dist_nonneg (x := c') (y := c)]
      linarith
    constructor <;> linarith
  obtain ⟨cstar, _, hcstar_min⟩ :=
    (isCompact_closedBall x0 3).exists_isMinOn
      ⟨x0, Metric.mem_closedBall_self (by norm_num)⟩ hR2_cont.continuousOn
  have hR2_x0_le1 : R2 x0 ≤ 1 := by
    obtain ⟨xm, hxm, hxm_eq⟩ := (hR2_attains x0).2
    rw [← hxm_eq]; exact hK'_diam xm hxm x0 (subset_closure hx0)
  have hR2_cstar_le1 : R2 cstar ≤ 1 :=
    (hcstar_min (Metric.mem_closedBall_self (by norm_num))).trans hR2_x0_le1
  have hR2_global : ∀ c : Fin d → ℝ, R2 cstar ≤ R2 c := by
    intro c
    by_cases hc : c ∈ Metric.closedBall x0 3
    · exact hcstar_min hc
    · rw [Metric.mem_closedBall] at hc; push Not at hc
      have hgt : 3 < dist x0 c := by rwa [dist_comm]
      have hex_k : ∃ i : Fin d, 3 < |x0 i - c i| := by
        by_contra hall; push Not at hall
        have : dist x0 c ≤ 3 :=
          (dist_pi_le_iff (by norm_num)).mpr fun i => by rw [Real.dist_eq]; exact hall i
        linarith
      obtain ⟨i, hi⟩ := hex_k
      have hns : 9 < normSq (fun l => x0 l - c l) := by
        have h1 : (x0 i - c i) ^ 2 ≤ normSq (fun l => x0 l - c l) :=
          Finset.single_le_sum (f := fun l => (x0 l - c l) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        have h2 : (3 : ℝ) ^ 2 < |x0 i - c i| ^ 2 := by
          have := mul_lt_mul'' hi hi (by norm_num) (by norm_num)
          rwa [← sq, ← sq] at this
        rw [sq_abs] at h2; linarith
      have hx0_le : normSq (fun l => x0 l - c l) ≤ R2 c := (hR2_attains c).1 x0 (subset_closure hx0)
      linarith
  have hR2_nonneg : 0 ≤ R2 cstar := by
    obtain ⟨xm, _, hxm_eq⟩ := (hR2_attains cstar).2
    rw [← hxm_eq]; exact normSq_nonneg _
  set r : ℝ := Real.sqrt (R2 cstar)
  have hr_sq : r ^ 2 = R2 cstar := Real.sq_sqrt hR2_nonneg
  refine ⟨cstar, r, hK'_comp, hK'_diam, Real.sqrt_nonneg _, by linarith,
    fun x hx => by rw [hr_sq]; exact (hR2_attains cstar).1 x hx,
    by obtain ⟨xm, hxm, hxm_eq⟩ := (hR2_attains cstar).2
       exact ⟨xm, hxm, by rw [hr_sq]; exact hxm_eq⟩,
    fun c => by
      obtain ⟨xm, hxm, hxm_eq⟩ := (hR2_attains c).2
      exact ⟨xm, hxm, by rw [hr_sq, hxm_eq]; exact hR2_global c⟩⟩

/-- Optimality separation: the minimum-norm `(d+1)`-point convex combination `v` of `S`
    satisfies `normSq v ≤ dot v u` for every `u ∈ S`. -/
private lemma min_normSq_sep {d : ℕ} (S : Set (Fin d → ℝ))
    (wstar : Fin (d + 1) → ℝ) (ustar : Fin (d + 1) → Fin d → ℝ)
    (hwstar0 : ∀ i, 0 ≤ wstar i) (hwstar1 : ∑ i : Fin (d + 1), wstar i = 1)
    (hustar : ∀ i, ustar i ∈ S)
    (hmin : ∀ (w' : Fin (d + 1) → ℝ) (u' : Fin (d + 1) → Fin d → ℝ),
      (∀ i, 0 ≤ w' i) → (∑ i : Fin (d + 1), w' i = 1) → (∀ i, u' i ∈ S) →
      normSq (fun k => ∑ i : Fin (d + 1), wstar i * ustar i k) ≤
        normSq (fun k => ∑ i : Fin (d + 1), w' i * u' i k)) :
    let v : Fin d → ℝ := fun k => ∑ i : Fin (d + 1), wstar i * ustar i k
    ∀ u ∈ S, normSq v ≤ dot v u := by
  intro v u hu
  by_contra hlt
  push Not at hlt
  let diff : Fin d → ℝ := fun k => u k - v k
  have hdot_neg : dot v diff < 0 := by
    have : dot v diff = dot v u - normSq v := by
      simp only [dot, normSq, diff, mul_sub, Finset.sum_sub_distrib, sq]
    linarith
  set t : ℝ := min 1 (-dot v diff / (normSq diff + 1))
  have ht_pos : 0 < t :=
    lt_min one_pos (div_pos (by linarith) (by linarith [normSq_nonneg diff]))
  have ht_le1 : t ≤ 1 := min_le_left _ _
  have ht_le_rat : t ≤ -dot v diff / (normSq diff + 1) := min_le_right _ _
  let w_big : Fin (d + 2) → ℝ := Fin.snoc (fun i => (1 - t) * wstar i) t
  let u_big : Fin (d + 2) → Fin d → ℝ := Fin.snoc ustar u
  have hw_big0 : ∀ i, 0 ≤ w_big i := fun i => Fin.lastCases (by simp [w_big]; linarith)
    (fun i' => by
      simp only [w_big, Fin.snoc_castSucc]; exact mul_nonneg (by linarith) (hwstar0 i')) i
  have hw_big1 : ∑ i : Fin (d + 2), w_big i = 1 := by
    rw [Fin.sum_univ_castSucc]
    simp only [w_big, Fin.snoc_last, Fin.snoc_castSucc, ← Finset.mul_sum, hwstar1, mul_one]
    ring
  have hu_big : ∀ i, u_big i ∈ S := fun i =>
    Fin.lastCases (by simpa [u_big] using hu) (fun i' => by simpa [u_big] using hustar i') i
  obtain ⟨w', u', hw'0, hw'1, hu', hcomb⟩ :=
    caratheodory_drop S w_big u_big hw_big0 hw_big1 hu_big
  have hmin_le : normSq v ≤ normSq (fun k => ∑ i : Fin (d + 1), w' i * u' i k) :=
    hmin w' u' hw'0 hw'1 hu'
  have hvt_eq : (fun k => ∑ i : Fin (d + 1), w' i * u' i k) = fun k => v k + t * diff k := by
    funext k
    rw [hcomb k, Fin.sum_univ_castSucc]
    simp only [w_big, u_big, Fin.snoc_last, Fin.snoc_castSucc, diff, v]
    have h1 : ∑ i : Fin (d + 1), (1 - t) * wstar i * ustar i k =
        (1 - t) * ∑ i : Fin (d + 1), wstar i * ustar i k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1]; ring
  rw [hvt_eq] at hmin_le
  have hexp : normSq (fun k => v k + t * diff k) =
      normSq v + 2 * t * dot v diff + t ^ 2 * normSq diff := by
    simp only [normSq, dot]
    have h1 : ∀ k : Fin d, (v k + t * diff k) ^ 2 =
        (v k) ^ 2 + (2 * t) * (v k * diff k) + t ^ 2 * (diff k) ^ 2 := fun k => by ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  have htdiff : t * (normSq diff + 1) ≤ -dot v diff :=
    (le_div_iff₀ (by linarith [normSq_nonneg diff])).mp ht_le_rat
  have ht_nd : t * normSq diff ≤ -dot v diff := by linarith
  have ht2_nd : t ^ 2 * normSq diff ≤ t * (-dot v diff) := by
    have := mul_le_mul_of_nonneg_left ht_nd (le_of_lt ht_pos)
    linarith [show t * (t * normSq diff) = t ^ 2 * normSq diff by ring]
  have hneg_prod : t * dot v diff < 0 := mul_neg_of_pos_of_neg ht_pos hdot_neg
  have hlt_strict :
      normSq v + 2 * t * dot v diff + t ^ 2 * normSq diff < normSq v := by linarith
  linarith

/-- Perturbing a global minimum enclosing ball center `cstar` along a separating direction `v`
    strictly decreases the enclosing radius, yielding a contradiction. -/
private lemma min_enclosing_ball_contradiction_of_sep {d : ℕ}
    (K' : Set (Fin d → ℝ)) (hK'_comp : IsCompact K') (hK'_closed : IsClosed K')
    (cstar v : Fin d → ℝ) (r : ℝ)
    (hball : ∀ x ∈ K', normSq (fun i => x i - cstar i) ≤ r ^ 2)
    (hatt : ∃ x ∈ K', normSq (fun i => x i - cstar i) = r ^ 2)
    (hglobal : ∀ c : Fin d → ℝ, ∃ x ∈ K', r ^ 2 ≤ normSq (fun i => x i - c i))
    (hv_pos : 0 < normSq v)
    (hsep : ∀ u, (fun i => u i + cstar i) ∈ K' → normSq u = r ^ 2 → normSq v ≤ dot v u) :
    False := by
  set δ : ℝ := normSq v
  have hδ_pos : 0 < δ := hv_pos
  have hr_pos : 0 < r ^ 2 := by
    by_contra hle; push Not at hle
    have hr0 : r ^ 2 = 0 := le_antisymm hle (sq_nonneg r)
    obtain ⟨xm, hxm, hxm_eq⟩ := hatt
    let u0 : Fin d → ℝ := fun i => xm i - cstar i
    have hu0_mem : (fun i => u0 i + cstar i) ∈ K' := by
      convert hxm using 1; funext i; simp [u0]
    have hu0_zero : normSq u0 = 0 := by rw [hxm_eq, hr0]
    have hsep0 := hsep u0 hu0_mem hxm_eq
    have hcs := cauchy_schwarz v u0
    rw [hu0_zero, mul_zero] at hcs
    have hdot0 : dot v u0 = 0 := sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _))
    linarith
  let Kfar : Set (Fin d → ℝ) := {x ∈ K' | dot v (fun i => x i - cstar i) ≤ δ / 2}
  have hKfar_closed : IsClosed Kfar :=
    hK'_closed.inter (isClosed_le ((continuous_dot_left v).comp
      (continuous_pi fun i => (continuous_apply i).sub continuous_const)) continuous_const)
  have hKfar_comp : IsCompact Kfar := hK'_comp.of_isClosed_subset hKfar_closed (fun _ hx => hx.1)
  have hKfar_lt : ∀ x ∈ Kfar, normSq (fun i => x i - cstar i) < r ^ 2 := by
    intro x hx
    have hle : normSq (fun i => x i - cstar i) ≤ r ^ 2 := hball x hx.1
    refine lt_of_le_of_ne hle fun heq => ?_
    have hmem : (fun i => (x i - cstar i) + cstar i) ∈ K' := by
      convert hx.1 using 1; funext i; ring
    have hge := hsep _ hmem heq
    have hle2 := hx.2
    linarith
  have hex_M : ∃ M : ℝ, M < r ^ 2 ∧ ∀ x ∈ Kfar, normSq (fun i => x i - cstar i) ≤ M := by
    by_cases hne : Kfar.Nonempty
    · have hcont : Continuous (fun x : Fin d → ℝ => normSq (fun i => x i - cstar i)) :=
        continuous_normSq.comp (continuous_pi fun i => (continuous_apply i).sub continuous_const)
      obtain ⟨xm, hxm, hmax⟩ := hKfar_comp.exists_isMaxOn hne hcont.continuousOn
      exact ⟨normSq (fun i => xm i - cstar i), hKfar_lt xm hxm, fun x hx => hmax hx⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨0, hr_pos, fun x hx => by rw [hne] at hx; exact False.elim hx⟩
  obtain ⟨M, hM_lt, hM_bound⟩ := hex_M
  set B : ℝ := 2 * (δ + r ^ 2) + δ
  have hB_pos : 0 < B := by simp only [B]; linarith
  set ε : ℝ := min (1 / 2) ((r ^ 2 - M) / (2 * B))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_le_gap : ε ≤ (r ^ 2 - M) / (2 * B) := min_le_right _ _
  let c_new : Fin d → ℝ := fun i => cstar i + ε * v i
  have hstrict : ∀ x ∈ K', normSq (fun i => x i - c_new i) < r ^ 2 := by
    intro x hx
    have hexp : normSq (fun i => x i - c_new i) =
        normSq (fun i => x i - cstar i) - 2 * ε * dot v (fun i => x i - cstar i) + ε ^ 2 * δ := by
      simp only [normSq, dot, c_new, δ]
      have h1 : ∀ i : Fin d, (x i - (cstar i + ε * v i)) ^ 2 =
          (x i - cstar i) ^ 2 - (2 * ε) * (v i * (x i - cstar i)) + ε ^ 2 * (v i) ^ 2 :=
        fun i => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexp]
    by_cases hfar : x ∈ Kfar
    · have hxM : normSq (fun i => x i - cstar i) ≤ M := hM_bound x hfar
      have hxR : normSq (fun i => x i - cstar i) ≤ r ^ 2 := hball x hx
      have hdot_lb : -(δ + r ^ 2) ≤ dot v (fun i => x i - cstar i) := by
        have hcs := cauchy_schwarz v (fun i => x i - cstar i)
        have h1 : δ * normSq (fun i => x i - cstar i) ≤ δ * r ^ 2 :=
          mul_le_mul_of_nonneg_left hxR (le_of_lt hδ_pos)
        have h2 : δ * r ^ 2 ≤ (δ + r ^ 2) ^ 2 := by
          have : (δ + r ^ 2) ^ 2 - δ * r ^ 2 = δ ^ 2 + δ * r ^ 2 + (r ^ 2) ^ 2 := by ring
          have hnn : 0 ≤ δ * r ^ 2 := mul_nonneg (le_of_lt hδ_pos) (le_of_lt hr_pos)
          linarith [sq_nonneg δ, sq_nonneg (r ^ 2)]
        have hsq : (dot v (fun i => x i - cstar i)) ^ 2 ≤ (δ + r ^ 2) ^ 2 :=
          hcs.trans (h1.trans h2)
        have habs := abs_le_of_sq_le_sq hsq (by linarith)
        exact (abs_le.mp habs).1
      have hε_sq : ε ^ 2 ≤ ε := by
        have := mul_le_mul_of_nonneg_left (by linarith : ε ≤ 1) (le_of_lt hε_pos)
        simpa [sq] using this
      have hεB : ε * B ≤ (r ^ 2 - M) / 2 := by
        have := (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * B)).mp hε_le_gap
        linarith
      have hterm1 : -2 * ε * dot v (fun i => x i - cstar i) ≤ 2 * ε * (δ + r ^ 2) := by
        have := mul_le_mul_of_nonneg_left
          (by linarith : -dot v (fun i => x i - cstar i) ≤ δ + r ^ 2)
          (by linarith : (0 : ℝ) ≤ 2 * ε)
        linarith
      have hterm2 : ε ^ 2 * δ ≤ ε * δ := mul_le_mul_of_nonneg_right hε_sq (le_of_lt hδ_pos)
      have hB_eq : 2 * ε * (δ + r ^ 2) + ε * δ = ε * B := by simp only [B]; ring
      linarith
    · have hdot_gt : δ / 2 < dot v (fun i => x i - cstar i) := by
        by_contra hle; push Not at hle; exact hfar ⟨hx, hle⟩
      have hxR : normSq (fun i => x i - cstar i) ≤ r ^ 2 := hball x hx
      have h1 : 2 * ε * (δ / 2) < 2 * ε * dot v (fun i => x i - cstar i) :=
        mul_lt_mul_of_pos_left hdot_gt (by linarith)
      have h2 : ε ^ 2 * δ ≤ (1 / 2) * (ε * δ) := by
        have := mul_le_mul_of_nonneg_right hε_le_half
          (mul_nonneg (le_of_lt hε_pos) (le_of_lt hδ_pos))
        linarith [show ε * (ε * δ) = ε ^ 2 * δ by ring]
      have h3 : 0 < ε * δ := mul_pos hε_pos hδ_pos
      linarith
  obtain ⟨xm, hxm, hxm_ge⟩ := hglobal c_new
  have hlt := hstrict xm hxm
  linarith

/-- Step B: At a global minimum enclosing ball `B(c*, r)` of a compact set `K'`,
    the origin lies in the `(d + 1)`-point convex hull of the shifted contact set `S`. -/
lemma exists_zero_in_contact_hull {d : ℕ}
    (K' : Set (Fin d → ℝ)) (hK'_comp : IsCompact K') (hK'_closed : IsClosed K')
    (cstar : Fin d → ℝ) (r : ℝ) (hr_sq_le1 : r ^ 2 ≤ 1)
    (hball : ∀ x ∈ K', normSq (fun i => x i - cstar i) ≤ r ^ 2)
    (hatt : ∃ x ∈ K', normSq (fun i => x i - cstar i) = r ^ 2)
    (hglobal : ∀ c : Fin d → ℝ, ∃ x ∈ K', r ^ 2 ≤ normSq (fun i => x i - c i)) :
    ∃ (wstar : Fin (d + 1) → ℝ) (ustar : Fin (d + 1) → Fin d → ℝ),
      (∀ i, 0 ≤ wstar i) ∧
      (∑ i : Fin (d + 1), wstar i = 1) ∧
      (∀ i, (fun k => ustar i k + cstar k) ∈ K' ∧ normSq (ustar i) = r ^ 2) ∧
      (∀ k : Fin d, ∑ i : Fin (d + 1), wstar i * ustar i k = 0) := by
  let S : Set (Fin d → ℝ) := {u | (fun i => u i + cstar i) ∈ K' ∧ normSq u = r ^ 2}
  have hS_ne : S.Nonempty := by
    obtain ⟨xm, hxm, hxm_eq⟩ := hatt
    exact ⟨fun i => xm i - cstar i, by convert hxm using 1; funext i; ring, hxm_eq⟩
  have hS_closed : IsClosed S := by
    have hshift : Continuous (fun u : Fin d → ℝ => fun i => u i + cstar i) :=
      continuous_pi fun i => (continuous_apply i).add continuous_const
    exact (hK'_closed.preimage hshift).inter (isClosed_eq continuous_normSq continuous_const)
  have hS_sub : S ⊆ Metric.closedBall 0 1 := fun u hu => by
    rw [Metric.mem_closedBall]
    refine dist_le_of_normSq_le (by norm_num) ?_
    have hsub : (fun i => u i - (0 : Fin d → ℝ) i) = u := by funext i; simp
    rw [hsub, hu.2]; linarith
  have hS_comp : IsCompact S := (isCompact_closedBall 0 1).of_isClosed_subset hS_closed hS_sub
  let Δ : Set (Fin (d + 1) → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i : Fin (d + 1), w i = 1}
  have hΔ_closed : IsClosed Δ := by
    have hΔ_eq : Δ = (⋂ i : Fin (d + 1), {w : Fin (d + 1) → ℝ | 0 ≤ w i}) ∩ {w | ∑ i, w i = 1} := by
      ext w; simp [Δ]
    rw [hΔ_eq]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i)
        continuous_const)
  have hΔ_sub : Δ ⊆ Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1) := fun w hw i _ => by
    refine ⟨hw.1 i, ?_⟩
    have hle : w i ≤ ∑ j : Fin (d + 1), w j :=
      Finset.single_le_sum (f := w) (fun j _ => hw.1 j) (Finset.mem_univ i)
    linarith [hw.2]
  have hΔ_comp : IsCompact Δ :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hΔ_closed hΔ_sub
  have hΔ_ne : Δ.Nonempty := by
    refine ⟨fun i => if i = 0 then 1 else 0, fun i => by dsimp only; split_ifs <;> norm_num, ?_⟩
    rw [Finset.sum_ite_eq']; simp
  let Spow : Set (Fin (d + 1) → Fin d → ℝ) := Set.pi Set.univ (fun _ => S)
  have hSpow_comp : IsCompact Spow := isCompact_univ_pi fun _ => hS_comp
  have hSpow_ne : Spow.Nonempty := by
    obtain ⟨u0, hu0⟩ := hS_ne
    exact ⟨fun _ => u0, fun _ _ => hu0⟩
  let Φobj : (Fin (d + 1) → ℝ) × (Fin (d + 1) → Fin d → ℝ) → ℝ :=
    fun p => normSq (fun k => ∑ i : Fin (d + 1), p.1 i * p.2 i k)
  have hΦobj_cont : Continuous Φobj :=
    continuous_normSq.comp (continuous_pi fun k => continuous_finsetSum Finset.univ fun i _ =>
      ((continuous_apply i).comp continuous_fst).mul
        ((continuous_apply k).comp ((continuous_apply i).comp continuous_snd)))
  obtain ⟨⟨wstar, ustar⟩, ⟨hwstar, hustar⟩, hmin⟩ :=
    (hΔ_comp.prod hSpow_comp).exists_isMinOn (hΔ_ne.prod hSpow_ne) hΦobj_cont.continuousOn
  let v : Fin d → ℝ := fun k => ∑ i : Fin (d + 1), wstar i * ustar i k
  have hv_zero : normSq v = 0 := by
    by_contra hnz
    have hv_pos : 0 < normSq v := lt_of_le_of_ne (normSq_nonneg v) (Ne.symm hnz)
    have hsep : ∀ u ∈ S, normSq v ≤ dot v u :=
      min_normSq_sep S wstar ustar hwstar.1 hwstar.2 (fun i => hustar i (Set.mem_univ _))
        (fun w' u' hw'0 hw'1 hu' => by
          have hmem' : (w', u') ∈ Δ ×ˢ Spow := ⟨⟨hw'0, hw'1⟩, fun i _ => hu' i⟩
          have hle : Φobj (wstar, ustar) ≤ Φobj (w', u') := hmin hmem'
          exact hle)
    exact min_enclosing_ball_contradiction_of_sep K' hK'_comp hK'_closed cstar v r
      hball hatt hglobal hv_pos (fun u hm hn => hsep u ⟨hm, hn⟩)
  have hv_coord : ∀ k : Fin d, ∑ i : Fin (d + 1), wstar i * ustar i k = 0 := by
    intro k
    have hle : (v k) ^ 2 ≤ normSq v :=
      Finset.single_le_sum (f := fun l => (v l) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
    have hsq0 : (v k) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq0
  exact ⟨wstar, ustar, hwstar.1, hwstar.2, fun i => hustar i (Set.mem_univ _), hv_coord⟩

/-- **Jung-Carathéodory Contact System Existence Theorem**:
    For every nonempty set `K ⊆ ℝ^(k0+1)` of squared diameter `≤ 1`, there exist a radius `r ≥ 0`,
    a Householder-aligned `ContactSystem (k0 + 1) (k0 + 2) r` with `w i0 ≥ 1/(k0 + 2)` and
    `u i0 = r • e_{last}`, and an isometric affine map `Φ(x) = H (x - c*)` sending `K`
    into `B(0, r)`
    with every contact point `u j` at squared distance `≤ 1` from every `Φ(x)` (`x ∈ K`). -/
theorem exists_aligned_contactSystem {k0 : ℕ}
    (K : Set (Fin (k0 + 1) → ℝ)) (hK_ne : K.Nonempty)
    (hK_diam : ∀ x ∈ K, ∀ y ∈ K, normSq (fun i => x i - y i) ≤ 1) :
    ∃ (r : ℝ) (cs : ContactSystem (k0 + 1) (k0 + 2) r) (i0 : Fin (k0 + 2))
      (Φ : (Fin (k0 + 1) → ℝ) → (Fin (k0 + 1) → ℝ)),
      0 ≤ r ∧
      (1 : ℝ) / ((k0 + 1 : ℕ) + 1 : ℝ) ≤ cs.w i0 ∧
      (∀ i : Fin (k0 + 1), cs.u i0 i = if i = Fin.last k0 then r else 0) ∧
      (∀ x y, normSq (fun i => Φ x i - Φ y i) = normSq (fun i => x i - y i)) ∧
      (∀ x ∈ K, normSq (Φ x) ≤ r ^ 2) ∧
      (∀ x ∈ K, ∀ j : Fin (k0 + 2), normSq (fun i => Φ x i - cs.u j i) ≤ 1) := by
  obtain ⟨cstar, r, hK'_comp, hK'_diam, hr_nonneg, hr_sq_le1, hball, hatt, hglobal⟩ :=
    exists_min_enclosing_ball (Nat.succ_pos k0) K hK_ne hK_diam
  obtain ⟨wstar, ustar, hw0, hw1, huS, hv_coord⟩ :=
    exists_zero_in_contact_hull (closure K) hK'_comp isClosed_closure
      cstar r hr_sq_le1 hball hatt hglobal
  have hex_i0 : ∃ i0 : Fin (k0 + 2), (1 : ℝ) / (((k0 + 1 : ℕ) : ℝ) + 1) ≤ wstar i0 := by
    by_contra hall; push Not at hall
    have hsum_lt : ∑ i : Fin (k0 + 2), wstar i <
        ∑ _i : Fin (k0 + 2), (1 : ℝ) / (((k0 + 1 : ℕ) : ℝ) + 1) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hall i
    have hrhs : ∑ _i : Fin (k0 + 2), (1 : ℝ) / (((k0 + 1 : ℕ) : ℝ) + 1) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; field_simp [show (k0 : ℝ) + 1 + 1 ≠ 0 by positivity]; ring
    linarith [hw1]
  obtain ⟨i0, hi0_w⟩ := hex_i0
  let e_last : Fin (k0 + 1) → ℝ := fun i => if i = Fin.last k0 then r else 0
  have he_norm : normSq e_last = r ^ 2 := by
    simp only [normSq, e_last]
    have h1 : ∀ i : Fin (k0 + 1), (if i = Fin.last k0 then r else 0) ^ 2 =
        if i = Fin.last k0 then r ^ 2 else 0 := fun i => by split_ifs <;> ring
    simp_rw [h1]; rw [Finset.sum_ite_eq']; simp
  let a_ref : Fin (k0 + 1) → ℝ := fun i => ustar i0 i - e_last i
  let Φ : (Fin (k0 + 1) → ℝ) → (Fin (k0 + 1) → ℝ) :=
    fun x => householder a_ref (fun i => x i - cstar i)
  let u_rot : Fin (k0 + 2) → Fin (k0 + 1) → ℝ := fun j => householder a_ref (ustar j)
  have hu_rot_norm : ∀ j : Fin (k0 + 2), normSq (u_rot j) = r ^ 2 := fun j => by
    rw [householder_normSq]; exact (huS j).2
  have hu_rot_sum : ∀ k : Fin (k0 + 1), ∑ j : Fin (k0 + 2), wstar j * u_rot j k = 0 := by
    intro k
    rw [householder_sum a_ref wstar ustar k]
    have hzero : (fun l => ∑ j : Fin (k0 + 2), wstar j * ustar j l) = 0 := funext hv_coord
    rw [hzero]
    unfold householder
    split_ifs with ha
    · rfl
    · have : dot a_ref 0 = 0 := by simp [dot]
      simp [this]
  have hu_rot_diam : ∀ j l : Fin (k0 + 2), normSq (fun i => u_rot j i - u_rot l i) ≤ 1 := by
    intro j l
    have hsub : (fun i => u_rot j i - u_rot l i) =
        householder a_ref (fun i => ustar j i - ustar l i) :=
      (householder_sub a_ref (ustar j) (ustar l)).symm
    rw [hsub, householder_normSq]
    have hd := hK'_diam _ (huS j).1 _ (huS l).1
    convert hd using 2; funext i; ring
  let cs : ContactSystem (k0 + 1) (k0 + 2) r :=
    { u := u_rot
      w := wstar
      hw_nonneg := hw0
      hw_sum := hw1
      hu_norm := hu_rot_norm
      hu_diam := hu_rot_diam
      hu_bary := hu_rot_sum }
  refine ⟨r, cs, i0, Φ, hr_nonneg, hi0_w, ?_, ?_, ?_, ?_⟩
  · intro i
    have hmap : u_rot i0 = e_last :=
      householder_map_equal_norm (ustar i0) e_last ((huS i0).2.trans he_norm.symm)
    exact congrFun hmap i
  · intro x y
    have hsub : (fun i => Φ x i - Φ y i) = householder a_ref (fun i => x i - y i) := by
      have := householder_sub a_ref (fun i => x i - cstar i) (fun i => y i - cstar i)
      rw [← this]; congr 1; funext i; ring
    rw [hsub, householder_normSq]
  · intro x hx
    rw [householder_normSq]
    exact hball x (subset_closure hx)
  · intro x hx j
    have hsub : (fun i => Φ x i - cs.u j i) =
        householder a_ref (fun i => (x i - cstar i) - ustar j i) :=
      (householder_sub a_ref _ _).symm
    rw [hsub, householder_normSq]
    have hd := hK'_diam x (subset_closure hx) _ (huS j).1
    convert hd using 2; funext i; ring

/-! ### Part 5: Completely Unconditional World-Record Theorems -/

/-- **Unconditional Theorem 1 (`b(8) ≤ 79`)**:
    Every subset `K ⊆ ℝ^8` of Euclidean squared diameter `≤ 1` (no compactness, convexity, or
    ball-inscribed hypotheses!) can be covered by `79` subsets each of squared diameter
    `≤ 9999/10000 < 1`. -/
theorem borsuk_eight_unconditional (K : Set (Fin 8 → ℝ))
    (hK : ∀ x ∈ K, ∀ y ∈ K, normSq (fun k => x k - y k) ≤ 1) :
    ∃ (cover : Fin 79 → Set (Fin 8 → ℝ)),
      (∀ x ∈ K, ∃ a : Fin 79, x ∈ cover a) ∧
      (∀ a : Fin 79, ∀ x ∈ cover a, ∀ y ∈ cover a,
        normSq (fun k => x k - y k) ≤ 9999 / 10000) := by
  by_cases hne : K.Nonempty
  · obtain ⟨r, cs, i0, Φ, hr0, hw1, hu1, hΦ_iso, hΦ_ball, hΦ_u⟩ :=
      exists_aligned_contactSystem (k0 := 7) K hne hK
    let Krot : Set (Fin 8 → ℝ) := Φ '' K
    have hKrot_ball : ∀ y ∈ Krot, normSq y ≤ r ^ 2 := by
      rintro _ ⟨x, hx, rfl⟩; exact hΦ_ball x hx
    have hKrot_diam : ∀ y1 ∈ Krot, ∀ y2 ∈ Krot, normSq (fun k => y1 k - y2 k) ≤ 1 := by
      rintro _ ⟨x1, hx1, rfl⟩ _ ⟨x2, hx2, rfl⟩
      rw [hΦ_iso]; exact hK x1 hx1 x2 hx2
    have hKrot_u : ∀ y ∈ Krot, ∀ j : Fin 9, normSq (fun k => y k - cs.u j k) ≤ 1 := by
      rintro _ ⟨x, hx, rfl⟩ j; exact hΦ_u x hx j
    have hw1' : (1 / 9 : ℝ) ≤ cs.w i0 := by norm_num at hw1 ⊢; exact hw1
    obtain ⟨cov, hcov, hdiam⟩ :=
      borsuk_eight_le_79 cs hr0 i0 hw1' hu1 Krot hKrot_ball hKrot_diam hKrot_u
    refine ⟨fun a => {x ∈ K | Φ x ∈ cov a}, ?_, ?_⟩
    · intro x hx
      obtain ⟨a, ha⟩ := hcov (Φ x) ⟨x, hx, rfl⟩
      exact ⟨a, hx, ha⟩
    · intro a x hx y hy
      rw [← hΦ_iso]
      exact hdiam a (Φ x) hx.2 (Φ y) hy.2
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨fun _ => ∅, fun x hx => by rw [hne] at hx; exact False.elim hx,
      fun _ _ hx => False.elim hx⟩

/-- **Unconditional Theorem 2 (`b(6) ≤ 27`, NEW WORLD RECORD beating Tolmachev's `31` by 4!)**:
    Every subset `K ⊆ ℝ^6` of Euclidean squared diameter `≤ 1` (no compactness, convexity, or
    ball-inscribed hypotheses!) can be covered by `27` subsets each of squared diameter
    `≤ 9999/10000 < 1`. -/
theorem borsuk_six_unconditional (K : Set (Fin 6 → ℝ))
    (hK : ∀ x ∈ K, ∀ y ∈ K, normSq (fun k => x k - y k) ≤ 1) :
    ∃ (cover : Fin 27 → Set (Fin 6 → ℝ)),
      (∀ x ∈ K, ∃ a : Fin 27, x ∈ cover a) ∧
      (∀ a : Fin 27, ∀ x ∈ cover a, ∀ y ∈ cover a,
        normSq (fun k => x k - y k) ≤ 9999 / 10000) := by
  by_cases hne : K.Nonempty
  · obtain ⟨r, cs, i0, Φ, hr0, hw1, hu1, hΦ_iso, hΦ_ball, hΦ_u⟩ :=
      exists_aligned_contactSystem (k0 := 5) K hne hK
    let Krot : Set (Fin 6 → ℝ) := Φ '' K
    have hKrot_ball : ∀ y ∈ Krot, normSq y ≤ r ^ 2 := by
      rintro _ ⟨x, hx, rfl⟩; exact hΦ_ball x hx
    have hKrot_diam : ∀ y1 ∈ Krot, ∀ y2 ∈ Krot, normSq (fun k => y1 k - y2 k) ≤ 1 := by
      rintro _ ⟨x1, hx1, rfl⟩ _ ⟨x2, hx2, rfl⟩
      rw [hΦ_iso]; exact hK x1 hx1 x2 hx2
    have hKrot_u : ∀ y ∈ Krot, ∀ j : Fin 7, normSq (fun k => y k - cs.u j k) ≤ 1 := by
      rintro _ ⟨x, hx, rfl⟩ j; exact hΦ_u x hx j
    have hw1' : (1 / 7 : ℝ) ≤ cs.w i0 := by norm_num at hw1 ⊢; exact hw1
    obtain ⟨cov, hcov, hdiam⟩ :=
      borsuk_six_le_27 cs hr0 i0 hw1' hu1 Krot hKrot_ball hKrot_diam hKrot_u
    refine ⟨fun a => {x ∈ K | Φ x ∈ cov a}, ?_, ?_⟩
    · intro x hx
      obtain ⟨a, ha⟩ := hcov (Φ x) ⟨x, hx, rfl⟩
      exact ⟨a, hx, ha⟩
    · intro a x hx y hy
      rw [← hΦ_iso]
      exact hdiam a (Φ x) hx.2 (Φ y) hy.2
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨fun _ => ∅, fun x hx => by rw [hne] at hx; exact False.elim hx,
      fun _ _ hx => False.elim hx⟩

/-- Scale-invariant version of `borsuk_eight_unconditional` for any positive diameter `D > 0`. -/
theorem borsuk_eight {D : ℝ} (hD : 0 < D) (K : Set (Fin 8 → ℝ))
    (hK : ∀ x ∈ K, ∀ y ∈ K, normSq (fun k => x k - y k) ≤ D ^ 2) :
    ∃ (cover : Fin 79 → Set (Fin 8 → ℝ)),
      (∀ x ∈ K, ∃ a : Fin 79, x ∈ cover a) ∧
      (∀ a : Fin 79, ∀ x ∈ cover a, ∀ y ∈ cover a,
        normSq (fun k => x k - y k) ≤ (9999 / 10000) * D ^ 2) := by
  let scale : (Fin 8 → ℝ) → (Fin 8 → ℝ) := fun x k => x k / D
  have hscale_ns : ∀ x y : Fin 8 → ℝ,
      normSq (fun k => scale x k - scale y k) = normSq (fun k => x k - y k) / D ^ 2 := by
    intro x y
    simp only [normSq, scale]
    have h1 : ∀ k, (x k / D - y k / D) ^ 2 = (x k - y k) ^ 2 * (D ^ 2)⁻¹ := fun k => by
      field_simp [ne_of_gt hD]
    simp_rw [h1, ← Finset.sum_mul, div_eq_mul_inv]
  have hK' : ∀ u ∈ scale '' K, ∀ v ∈ scale '' K, normSq (fun k => u k - v k) ≤ 1 := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hscale_ns, div_le_one (sq_pos_of_pos hD)]
    exact hK x hx y hy
  obtain ⟨cov, hcov, hdiam⟩ := borsuk_eight_unconditional (scale '' K) hK'
  refine ⟨fun a => {x ∈ K | scale x ∈ cov a}, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, ha⟩ := hcov (scale x) ⟨x, hx, rfl⟩
    exact ⟨a, hx, ha⟩
  · intro a x hx y hy
    have h := hdiam a (scale x) hx.2 (scale y) hy.2
    rw [hscale_ns, div_le_iff₀ (sq_pos_of_pos hD)] at h
    exact h

/-- Scale-invariant version of `borsuk_six_unconditional` for any positive diameter `D > 0`. -/
theorem borsuk_six {D : ℝ} (hD : 0 < D) (K : Set (Fin 6 → ℝ))
    (hK : ∀ x ∈ K, ∀ y ∈ K, normSq (fun k => x k - y k) ≤ D ^ 2) :
    ∃ (cover : Fin 27 → Set (Fin 6 → ℝ)),
      (∀ x ∈ K, ∃ a : Fin 27, x ∈ cover a) ∧
      (∀ a : Fin 27, ∀ x ∈ cover a, ∀ y ∈ cover a,
        normSq (fun k => x k - y k) ≤ (9999 / 10000) * D ^ 2) := by
  let scale : (Fin 6 → ℝ) → (Fin 6 → ℝ) := fun x k => x k / D
  have hscale_ns : ∀ x y : Fin 6 → ℝ,
      normSq (fun k => scale x k - scale y k) = normSq (fun k => x k - y k) / D ^ 2 := by
    intro x y
    simp only [normSq, scale]
    have h1 : ∀ k, (x k / D - y k / D) ^ 2 = (x k - y k) ^ 2 * (D ^ 2)⁻¹ := fun k => by
      field_simp [ne_of_gt hD]
    simp_rw [h1, ← Finset.sum_mul, div_eq_mul_inv]
  have hK' : ∀ u ∈ scale '' K, ∀ v ∈ scale '' K, normSq (fun k => u k - v k) ≤ 1 := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hscale_ns, div_le_one (sq_pos_of_pos hD)]
    exact hK x hx y hy
  obtain ⟨cov, hcov, hdiam⟩ := borsuk_six_unconditional (scale '' K) hK'
  refine ⟨fun a => {x ∈ K | scale x ∈ cov a}, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, ha⟩ := hcov (scale x) ⟨x, hx, rfl⟩
    exact ⟨a, hx, ha⟩
  · intro a x hx y hy
    have h := hdiam a (scale x) hx.2 (scale y) hy.2
    rw [hscale_ns, div_le_iff₀ (sq_pos_of_pos hD)] at h
    exact h


end BorsukCov

end

end Papers.borsuk_d6_d8
