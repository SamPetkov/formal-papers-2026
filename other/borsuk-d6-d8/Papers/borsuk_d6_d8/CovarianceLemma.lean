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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Contact-Point Covariance Lemma for Borsuk's Conjecture

Purely algebraic, eigenvalue-free formalization of the weighted contact-point covariance
inequality (arbitrary dimension `d`) used to prove `b(8) ≤ 79` and `b(6) ≤ 27`.
-/

namespace Papers.borsuk_d6_d8

@[expose] public section

namespace BorsukCov

noncomputable section

open Finset BigOperators

/-- Standard Euclidean inner product on `Fin d → ℝ`. -/
def dot {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  ∑ k : Fin d, x k * y k

/-- Standard squared Euclidean norm on `Fin d → ℝ`. -/
def normSq {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  ∑ k : Fin d, (x k) ^ 2

lemma normSq_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ normSq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma dot_self {d : ℕ} (x : Fin d → ℝ) : dot x x = normSq x := by
  simp only [dot, normSq, sq]

lemma dot_comm {d : ℕ} (x y : Fin d → ℝ) : dot x y = dot y x := by
  simp only [dot, mul_comm]

lemma normSq_sub {d : ℕ} (x y : Fin d → ℝ) :
    normSq (fun k => x k - y k) = normSq x + normSq y - 2 * dot x y := by
  simp only [normSq, dot, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

lemma normSq_add {d : ℕ} (x y : Fin d → ℝ) :
    normSq (fun k => x k + y k) = normSq x + normSq y + 2 * dot x y := by
  simp only [normSq, dot, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

lemma parallelogram {d : ℕ} (x y : Fin d → ℝ) :
    normSq (fun k => x k + y k) + normSq (fun k => x k - y k) = 2 * (normSq x + normSq y) := by
  rw [normSq_add, normSq_sub]; ring

/-- Elementary Cauchy-Schwarz inequality on `Fin d → ℝ`: `(dot x y)^2 ≤ normSq x * normSq y`. -/
lemma cauchy_schwarz {d : ℕ} (x y : Fin d → ℝ) :
    (dot x y) ^ 2 ≤ normSq x * normSq y := by
  have h : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, (x i * y j - x j * y i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ i : Fin d, ∑ j : Fin d, (x i * y j - x j * y i) ^ 2 =
      2 * (normSq x * normSq y - (dot x y) ^ 2) := by
    have h1 : ∀ i j : Fin d, (x i * y j - x j * y i) ^ 2 =
        (x i) ^ 2 * (y j) ^ 2 + (x j) ^ 2 * (y i) ^ 2 - 2 * (x i * y i) * (x j * y j) := by
      intro i j; ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have ha : ∑ i : Fin d, ∑ j : Fin d, (x i) ^ 2 * (y j) ^ 2 = normSq x * normSq y := by
      simp only [normSq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
    have hb : ∑ i : Fin d, ∑ j : Fin d, (x j) ^ 2 * (y i) ^ 2 = normSq x * normSq y := by
      rw [Finset.sum_comm]
      exact ha
    have hc : ∑ i : Fin d, ∑ j : Fin d, 2 * (x i * y i) * (x j * y j) = 2 * (dot x y) ^ 2 := by
      rw [sq, dot, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [ha, hb, hc]; ring
  linarith

/-- A contact-point system on the minimum enclosing sphere of radius `r` in `ℝ^d`. -/
structure ContactSystem (d m : ℕ) (r : ℝ) where
  /-- Contact point vectors on the sphere of radius `r` in `ℝ^d`. -/
  u : Fin m → Fin d → ℝ
  /-- Nonnegative convex weights summing to `1`. -/
  w : Fin m → ℝ
  hw_nonneg : ∀ i, 0 ≤ w i
  hw_sum : ∑ i : Fin m, w i = 1
  hu_bary : ∀ k : Fin d, ∑ i : Fin m, w i * u i k = 0
  hu_norm : ∀ i : Fin m, normSq (u i) = r ^ 2
  hu_diam : ∀ i j : Fin m, normSq (fun k => u i k - u j k) ≤ 1

/-- The weighted covariance quadratic form `C(x, y) = ∑ w_i ⟨u_i, x⟩ ⟨u_i, y⟩`. -/
def covForm {d m : ℕ} {r : ℝ} (cs : ContactSystem d m r) (x y : Fin d → ℝ) : ℝ :=
  ∑ i : Fin m, cs.w i * dot (cs.u i) x * dot (cs.u i) y

/-- The residual quadratic form `D(x, y) = c ⟨x, y⟩ - C(x, y)` where `c = 1/2 - r^2`. -/
def resForm {d m : ℕ} {r : ℝ} (cs : ContactSystem d m r) (x y : Fin d → ℝ) : ℝ :=
  (1 / 2 - r ^ 2) * dot x y - covForm cs x y

lemma ContactSystem.dot_ge_neg_c {d m : ℕ} {r : ℝ} (cs : ContactSystem d m r) (i j : Fin m) :
    0 ≤ dot (cs.u i) (cs.u j) + (1 / 2 - r ^ 2) := by
  have hd := cs.hu_diam i j
  rw [normSq_sub, cs.hu_norm i, cs.hu_norm j] at hd
  linarith

lemma ContactSystem.sum_w_dot {d m : ℕ} {r : ℝ} (cs : ContactSystem d m r) (x : Fin d → ℝ) :
    ∑ i : Fin m, cs.w i * dot (cs.u i) x = 0 := by
  simp only [dot, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hk := cs.hu_bary k
  calc ∑ i : Fin m, cs.w i * (cs.u i k * x k)
      = (∑ i : Fin m, cs.w i * cs.u i k) * x k := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
    _ = 0 * x k := by rw [hk]
    _ = 0 := zero_mul _

/-- **Crucial Covariance PSD Inequality** (eigenvalue-free 5-line algebraic proof!):
    For every `x ∈ ℝ^d`, `∑ w_i ⟨u_i, x⟩^2 ≤ (1/2 - r^2) ‖x‖^2`, i.e. `D(x, x) ≥ 0`. -/
theorem covariance_psd {d m : ℕ} {r : ℝ} (cs : ContactSystem d m r) (x : Fin d → ℝ) :
    0 ≤ resForm cs x x := by
  set c : ℝ := 1 / 2 - r ^ 2
  set a : Fin m → ℝ := fun i => dot (cs.u i) x
  set S : ℝ := ∑ i : Fin m, cs.w i * (a i) ^ 2
  set v : Fin d → ℝ := fun k => ∑ i : Fin m, cs.w i * a i * cs.u i k
  have hS_nonneg : 0 ≤ S :=
    Finset.sum_nonneg fun i _ => mul_nonneg (cs.hw_nonneg i) (sq_nonneg _)
  have hcov_eq : covForm cs x x = S := by
    simp only [covForm, S, a, sq]; refine Finset.sum_congr rfl fun i _ => by ring
  -- Step 1: Nonnegative sum of squares gives ‖v‖^2 ≤ c * S
  have hsos_nonneg : 0 ≤ ∑ i : Fin m, ∑ j : Fin m,
      cs.w i * cs.w j * (dot (cs.u i) (cs.u j) + c) * (a i - a j) ^ 2 := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    exact mul_nonneg (mul_nonneg (mul_nonneg (cs.hw_nonneg i) (cs.hw_nonneg j))
      (cs.dot_ge_neg_c i j)) (sq_nonneg _)
  have hrow : ∀ i : Fin m, ∑ j : Fin m, cs.w j * (dot (cs.u i) (cs.u j) + c) = c := by
    intro i
    simp_rw [mul_add, Finset.sum_add_distrib]
    have h1 : ∑ j : Fin m, cs.w j * dot (cs.u i) (cs.u j) = 0 := by
      simp_rw [dot_comm (cs.u i)]
      exact cs.sum_w_dot (cs.u i)
    have h2 : ∑ j : Fin m, cs.w j * c = c := by
      rw [← Finset.sum_mul, cs.hw_sum, one_mul]
    linarith
  have hv_norm : normSq v = ∑ i : Fin m, ∑ j : Fin m,
      cs.w i * cs.w j * dot (cs.u i) (cs.u j) * (a i * a j) := by
    simp only [normSq, v, dot]
    calc ∑ k : Fin d, (∑ i : Fin m, cs.w i * a i * cs.u i k) ^ 2
        = ∑ k : Fin d, ∑ i : Fin m, ∑ j : Fin m,
            (cs.w i * a i * cs.u i k) * (cs.w j * a j * cs.u j k) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
      _ = ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin d,
            cs.w i * cs.w j * (cs.u i k * cs.u j k) * (a i * a j) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ i : Fin m, ∑ j : Fin m,
            cs.w i * cs.w j * (∑ k : Fin d, cs.u i k * cs.u j k) * (a i * a j) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
  have hsum_wa : ∑ i : Fin m, cs.w i * a i = 0 := cs.sum_w_dot x
  have hcross : ∑ i : Fin m, ∑ j : Fin m,
      cs.w i * cs.w j * (dot (cs.u i) (cs.u j) + c) * (a i * a j) = normSq v := by
    have hsplit : ∀ i j : Fin m,
        cs.w i * cs.w j * (dot (cs.u i) (cs.u j) + c) * (a i * a j) =
        cs.w i * cs.w j * dot (cs.u i) (cs.u j) * (a i * a j) +
        c * ((cs.w i * a i) * (cs.w j * a j)) := by intro i j; ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hzero : ∑ i : Fin m, ∑ j : Fin m, c * ((cs.w i * a i) * (cs.w j * a j)) = 0 := by
      calc ∑ i : Fin m, ∑ j : Fin m, c * ((cs.w i * a i) * (cs.w j * a j))
          = c * ((∑ i : Fin m, cs.w i * a i) * (∑ j : Fin m, cs.w j * a j)) := by
              rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
        _ = 0 := by rw [hsum_wa]; ring
    rw [hv_norm, hzero, add_zero]
  have hsos_eq : ∑ i : Fin m, ∑ j : Fin m,
      cs.w i * cs.w j * (dot (cs.u i) (cs.u j) + c) * (a i - a j) ^ 2 =
      2 * (c * S - normSq v) := by
    have hterm : ∀ i j : Fin m,
        cs.w i * cs.w j * (dot (cs.u i) (cs.u j) + c) * (a i - a j) ^ 2 =
        cs.w i * (a i) ^ 2 * (cs.w j * (dot (cs.u i) (cs.u j) + c)) +
        cs.w j * (a j) ^ 2 * (cs.w i * (dot (cs.u j) (cs.u i) + c)) -
        2 * (cs.w i * cs.w j * (dot (cs.u i) (cs.u j) + c) * (a i * a j)) := by
      intro i j; rw [dot_comm (cs.u j) (cs.u i)]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hA : ∑ i : Fin m, cs.w i * (a i) ^ 2 *
        ∑ j : Fin m, cs.w j * (dot (cs.u i) (cs.u j) + c) = c * S := by
      simp_rw [hrow, S, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hB : ∑ i : Fin m, ∑ j : Fin m,
        cs.w j * (a j) ^ 2 * (cs.w i * (dot (cs.u j) (cs.u i) + c)) = c * S := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hrow, S, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hA, hB, hcross]; ring
  have hv_le : normSq v ≤ c * S := by linarith
  -- Step 2: ⟨x, v⟩ = S and Cauchy-Schwarz gives S^2 ≤ ‖x‖^2 * ‖v‖^2 ≤ c * ‖x‖^2 * S
  have hxv : dot x v = S := by
    simp only [dot, v, S, a]
    calc ∑ k : Fin d, x k * ∑ i : Fin m, cs.w i * (∑ l : Fin d, cs.u i l * x l) * cs.u i k
        = ∑ i : Fin m, cs.w i * (∑ l : Fin d, cs.u i l * x l) * (∑ k : Fin d, cs.u i k * x k) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ i : Fin m, cs.w i * (∑ l : Fin d, cs.u i l * x l) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => by ring
  have hcs : S ^ 2 ≤ normSq x * normSq v := by
    rw [← hxv]; exact cauchy_schwarz x v
  have hS2 : S ^ 2 ≤ normSq x * (c * S) :=
    hcs.trans (mul_le_mul_of_nonneg_left hv_le (normSq_nonneg x))
  have hS_le : S ≤ c * normSq x := by
    rcases eq_or_lt_of_le hS_nonneg with h0 | hpos
    · -- S = 0: need 0 ≤ c * normSq x. Wait: is c ≥ 0?
      -- From hu_diam i i (or sum w_i w_j dot_ge_neg_c): c = ∑ w_i w_j (dot + c) ≥ 0!
      have hc_nonneg : 0 ≤ c := by
        have hsum_c : ∑ i : Fin m, cs.w i * c = c := by rw [← Finset.sum_mul, cs.hw_sum, one_mul]
        rw [← hsum_c]
        have h2 : ∑ i : Fin m, cs.w i * c =
            ∑ i : Fin m, ∑ j : Fin m, cs.w i * cs.w j * (dot (cs.u i) (cs.u j) + c) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          calc cs.w i * c
              = cs.w i * ∑ j : Fin m, cs.w j * (dot (cs.u i) (cs.u j) + c) := by rw [hrow i]
            _ = ∑ j : Fin m, cs.w i * cs.w j * (dot (cs.u i) (cs.u j) + c) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [h2]
        exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
          mul_nonneg (mul_nonneg (cs.hw_nonneg i) (cs.hw_nonneg j)) (cs.dot_ge_neg_c i j)
      rw [← h0]; exact mul_nonneg hc_nonneg (normSq_nonneg x)
    · nlinarith
  rw [resForm, dot_self, hcov_eq]
  simp only [c] at hS_le
  linarith

/-- **Eigenvalue-Free Trace Bound**:
    `D(z, z) ≤ (d/2 - (d+1) r^2) ‖z‖^2` for every `z ∈ ℝ^d`. -/
theorem covariance_trace_bound {d m : ℕ} {r : ℝ} (cs : ContactSystem d m r) (z : Fin d → ℝ) :
    resForm cs z z ≤ ((d : ℝ) / 2 - ((d : ℝ) + 1) * r ^ 2) * normSq z := by
  set c : ℝ := 1 / 2 - r ^ 2
  set nz : ℝ := normSq z
  have hnz_nonneg : 0 ≤ nz := normSq_nonneg z
  rcases eq_or_lt_of_le hnz_nonneg with h0 | hpos
  · have hz0 : ∀ k : Fin d, z k = 0 := by
      intro k
      have hk : (z k) ^ 2 ≤ nz :=
        Finset.single_le_sum (f := fun l => (z l) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
      have hsq : (z k) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsq
    have hdot0 : ∀ y, dot y z = 0 := fun y => Finset.sum_eq_zero fun k _ => by simp [hz0 k]
    have hres0 : resForm cs z z = 0 := by
      simp only [resForm, covForm, dot_self, hdot0, mul_zero, Finset.sum_const_zero, sub_zero]
      change (1 / 2 - r ^ 2) * nz = 0
      rw [← h0]; ring
    change resForm cs z z ≤ ((d : ℝ) / 2 - ((d : ℝ) + 1) * r ^ 2) * nz
    rw [hres0, ← h0]; norm_num
  · -- Apply `covariance_psd` to `v_l(k) = nz * δ_{lk} - z_l * z_k` and sum over `l`!
    set v : Fin d → Fin d → ℝ := fun l k => nz * (if l = k then (1 : ℝ) else 0) - z l * z k
    have hsum_nonneg : 0 ≤ ∑ l : Fin d, resForm cs (v l) (v l) :=
      Finset.sum_nonneg fun l _ => covariance_psd cs (v l)
    -- Identity 1: ∑_l normSq (v l) = (d - 1) * nz^2
    have hnorm_v : ∑ l : Fin d, normSq (v l) = ((d : ℝ) - 1) * nz ^ 2 := by
      have h1 : ∀ l : Fin d, normSq (v l) = nz ^ 2 - 2 * nz * (z l) ^ 2 + (z l) ^ 2 * nz := by
        intro l
        simp only [normSq, v]
        have hexp : ∀ k : Fin d,
            (nz * (if l = k then (1 : ℝ) else 0) - z l * z k) ^ 2 =
            (if l = k then nz ^ 2 - 2 * nz * (z l) ^ 2 else 0) + (z l) ^ 2 * (z k) ^ 2 := by
          intro k; split_ifs with hlk <;> subst_vars <;> ring
        simp_rw [hexp]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ← Finset.mul_sum]
        simp only [Finset.mem_univ, ↓reduceIte]; rfl
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      change (d : ℝ) * nz ^ 2 - 2 * nz * nz + nz * nz = ((d : ℝ) - 1) * nz ^ 2
      ring
    -- Identity 2: for any u, ∑_l (dot u (v l))^2 = nz * (nz * normSq u - (dot u z)^2)
    have hdot_v : ∀ u : Fin d → ℝ,
        ∑ l : Fin d, (dot u (v l)) ^ 2 = nz * (nz * normSq u - (dot u z) ^ 2) := by
      intro u
      have h1 : ∀ l : Fin d, dot u (v l) = nz * u l - z l * dot u z := by
        intro l
        simp only [dot, v]
        have hexp : ∀ k : Fin d,
            u k * (nz * (if l = k then (1 : ℝ) else 0) - z l * z k) =
            (if l = k then nz * u l else 0) - z l * (u k * z k) := by
          intro k; split_ifs with hlk <;> subst_vars <;> ring
        simp_rw [hexp]
        rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, ← Finset.mul_sum]
        simp only [Finset.mem_univ, ↓reduceIte]
      simp_rw [h1]
      have h2 : ∀ l : Fin d, (nz * u l - z l * dot u z) ^ 2 =
          nz ^ 2 * (u l) ^ 2 - 2 * nz * dot u z * (u l * z l) + (dot u z) ^ 2 * (z l) ^ 2 := by
        intro l; ring
      simp_rw [h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change nz ^ 2 * normSq u - 2 * nz * dot u z * dot u z + (dot u z) ^ 2 * nz =
        nz * (nz * normSq u - (dot u z) ^ 2)
      ring
    -- Sum resForm cs (v l) (v l) over l:
    have hsum_eq : ∑ l : Fin d, resForm cs (v l) (v l) =
        nz * (((d : ℝ) * c - r ^ 2) * nz - resForm cs z z) := by
      simp only [resForm, covForm, dot_self, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hnorm_v]
      have hcov_sum : ∑ l : Fin d, ∑ i : Fin m, cs.w i * dot (cs.u i) (v l) * dot (cs.u i) (v l) =
          nz * (nz * r ^ 2 - covForm cs z z) := by
        rw [Finset.sum_comm]
        have h3 : ∀ i : Fin m,
            ∑ l : Fin d, cs.w i * dot (cs.u i) (v l) * dot (cs.u i) (v l) =
            cs.w i * (nz * (nz * r ^ 2 - (dot (cs.u i) z) ^ 2)) := by
          intro i
          have h4 : ∑ l : Fin d, cs.w i * dot (cs.u i) (v l) * dot (cs.u i) (v l) =
              cs.w i * ∑ l : Fin d, (dot (cs.u i) (v l)) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
          rw [h4, hdot_v (cs.u i), cs.hu_norm i]
        simp_rw [h3]
        have h5 : ∑ i : Fin m, cs.w i * (nz * (nz * r ^ 2 - (dot (cs.u i) z) ^ 2)) =
            nz * (nz * r ^ 2 * (∑ i : Fin m, cs.w i) -
              ∑ i : Fin m, cs.w i * dot (cs.u i) z * dot (cs.u i) z) := by
          rw [mul_sub, ← mul_assoc, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [h5, cs.hw_sum, mul_one]; rfl
      rw [hcov_sum]
      change c * (((d : ℝ) - 1) * nz ^ 2) - nz * (nz * r ^ 2 - covForm cs z z) =
        nz * (((d : ℝ) * c - r ^ 2) * nz - (c * nz - covForm cs z z))
      ring
    have hkey : 0 ≤ nz * (((d : ℝ) * c - r ^ 2) * nz - resForm cs z z) := by
      linarith [hsum_nonneg, hsum_eq]
    have hcancel : 0 ≤ ((d : ℝ) * c - r ^ 2) * nz - resForm cs z z := by
      nlinarith
    have hcoeff : (d : ℝ) * c - r ^ 2 = (d : ℝ) / 2 - ((d : ℝ) + 1) * r ^ 2 := by
      simp only [c]; ring
    rw [hcoeff] at hcancel
    linarith

/-- **Jung's Theorem (2-line corollary of `covariance_psd` + `covariance_trace_bound`)**:
    Any contact-point system on a sphere of radius `r` in `ℝ^d` (`d > 0`) with pairwise
    distances `≤ 1`
    automatically obeys `r^2 ≤ d / (2 * (d + 1))`! -/
theorem jung_bound_of_contactSystem {d m : ℕ} (hd : 0 < d) {r : ℝ} (cs : ContactSystem d m r) :
    r ^ 2 ≤ (d : ℝ) / (2 * ((d : ℝ) + 1)) := by
  let z : Fin d → ℝ := fun k => if k = ⟨0, hd⟩ then 1 else 0
  have hz : normSq z = 1 := by
    simp only [normSq, z]
    have h : ∀ k : Fin d,
        (if k = ⟨0, hd⟩ then (1 : ℝ) else 0) ^ 2 = if k = ⟨0, hd⟩ then 1 else 0 := by
      intro k; split_ifs <;> norm_num
    simp_rw [h]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
  have h1 := covariance_psd cs z
  have h2 := covariance_trace_bound cs z
  rw [hz, mul_one] at h2
  have h3 : (0 : ℝ) ≤ (d : ℝ) / 2 - ((d : ℝ) + 1) * r ^ 2 := h1.trans h2
  have hd_pos : (0 : ℝ) < 2 * ((d : ℝ) + 1) := by positivity
  rw [le_div_iff₀ hd_pos]
  linarith

/-- Symmetric bilinear polarization: `-D(x, y) ≤ D(x - y, x - y) / 4`. -/
lemma neg_resForm_le {d m : ℕ} {r : ℝ} (cs : ContactSystem d m r) (x y : Fin d → ℝ) :
    -resForm cs x y ≤ resForm cs (fun k => x k - y k) (fun k => x k - y k) / 4 := by
  have hadd := covariance_psd cs (fun k => x k + y k)
  have hpol : resForm cs (fun k => x k - y k) (fun k => x k - y k) -
      resForm cs (fun k => x k + y k) (fun k => x k + y k) = -4 * resForm cs x y := by
    simp only [resForm, covForm, dot_self, normSq_sub, normSq_add]
    have hsub_dot : ∀ i : Fin m,
        dot (cs.u i) (fun k => x k - y k) = dot (cs.u i) x - dot (cs.u i) y := by
      intro i; simp only [dot, mul_sub, Finset.sum_sub_distrib]
    have hadd_dot : ∀ i : Fin m,
        dot (cs.u i) (fun k => x k + y k) = dot (cs.u i) x + dot (cs.u i) y := by
      intro i; simp only [dot, mul_add, Finset.sum_add_distrib]
    simp_rw [hsub_dot, hadd_dot]
    have hcsum :
        (∑ i : Fin m, cs.w i * (dot (cs.u i) x - dot (cs.u i) y) *
          (dot (cs.u i) x - dot (cs.u i) y)) -
        (∑ i : Fin m, cs.w i * (dot (cs.u i) x + dot (cs.u i) y) *
          (dot (cs.u i) x + dot (cs.u i) y)) =
        -4 * ∑ i : Fin m, cs.w i * dot (cs.u i) x * dot (cs.u i) y := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  linarith

/-- **Key Quantitative Weighted-Product Identity**:
    For any `x, y ∈ ℝ^d`, setting `δ_x = r^2 - ‖x‖^2`, `h_x = (1/2 - r^2) + δ_x/2`,
    `Q = ∑ w_i (⟨u_i, x⟩ + h_x)(⟨u_i, y⟩ + h_y)` satisfies:
    `Q = (1/2 - r^2) * (1 - ‖x - y‖^2) / 2 + δ_x * δ_y / 4 - D(x, y)`. -/
theorem weighted_product_identity {d m : ℕ} {r : ℝ} (cs : ContactSystem d m r)
    (x y : Fin d → ℝ) :
    let c := 1 / 2 - r ^ 2
    let dx := r ^ 2 - normSq x
    let dy := r ^ 2 - normSq y
    let hx := c + dx / 2
    let hy := c + dy / 2
    (∑ i : Fin m, cs.w i * (dot (cs.u i) x + hx) * (dot (cs.u i) y + hy)) =
      c * (1 - normSq (fun k => x k - y k)) / 2 + dx * dy / 4 - resForm cs x y := by
  intro c dx dy hx hy
  have hexp : ∑ i : Fin m, cs.w i * (dot (cs.u i) x + hx) * (dot (cs.u i) y + hy) =
      covForm cs x y + hy * (∑ i : Fin m, cs.w i * dot (cs.u i) x) +
      hx * (∑ i : Fin m, cs.w i * dot (cs.u i) y) + hx * hy * (∑ i : Fin m, cs.w i) := by
    simp only [covForm, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hexp, cs.sum_w_dot x, cs.sum_w_dot y, cs.hw_sum]
  have hres : covForm cs x y = c * dot x y - resForm cs x y := by
    simp only [resForm, c]; ring
  rw [hres, normSq_sub]
  simp only [c, dx, dy, hx, hy]
  ring

/-- **Quantitative Upper-Cap Diameter Theorem** (uniform gap `1 - eps`, NO compactness needed!):
    If `K` has contact system `cs` with distinguished contact `i0` having `w i0 ≥ 1/(d+1)` and
    `u i0 = r • e_{k0}`, and `x, y ∈ K` lie in the cap `x k0 ≥ xm`, `y k0 ≥ xm`,
    then `‖x - y‖^2 ≤ 1 - eps` whenever the explicit algebraic gap inequality holds. -/
theorem covariance_cap_diam_sq_le {d m : ℕ} {r r_lo xm eps : ℝ}
    (cs : ContactSystem d m r)
    (i0 : Fin m) (k0 : Fin d)
    (hr_lo : 0 < r_lo) (hr_ge : r_lo ≤ r)
    (hr_jung : r ^ 2 ≤ (d : ℝ) / (2 * ((d : ℝ) + 1)))
    (hxm : 0 ≤ xm)
    (hw1 : (1 : ℝ) / ((d : ℝ) + 1) ≤ cs.w i0)
    (hu1 : ∀ k : Fin d, cs.u i0 k = if k = k0 then r else 0)
    (_heps_nonneg : 0 ≤ eps)
    (x y : Fin d → ℝ)
    (hx_ball : normSq x ≤ r ^ 2) (hy_ball : normSq y ≤ r ^ 2)
    (hxy_diam : normSq (fun k => x k - y k) ≤ 1)
    (hx_u : ∀ i : Fin m, normSq (fun k => x k - cs.u i k) ≤ 1)
    (hy_u : ∀ i : Fin m, normSq (fun k => y k - cs.u i k) ≤ 1)
    (hx_cap : xm ≤ x k0) (hy_cap : xm ≤ y k0)
    (hgap :
      let c_lo : ℝ := 1 / (2 * ((d : ℝ) + 1))
      let trD_hi : ℝ := (d : ℝ) / 2 - ((d : ℝ) + 1) * r_lo ^ 2
      let S_hi : ℝ := (d : ℝ) / ((d : ℝ) + 1) - (1 - eps) / 2 - 2 * xm ^ 2
      (1 / ((d : ℝ) + 1)) * (r_lo * xm + c_lo) ^ 2 >
        (1 / 2 - r_lo ^ 2) * eps / 2 + (max 0 S_hi) ^ 2 / 16 + trD_hi / 4) :
    normSq (fun k => x k - y k) ≤ 1 - eps := by
  by_contra hlt
  push Not at hlt
  set c : ℝ := 1 / 2 - r ^ 2
  set dx : ℝ := r ^ 2 - normSq x
  set dy : ℝ := r ^ 2 - normSq y
  set hx : ℝ := c + dx / 2
  set hy : ℝ := c + dy / 2
  have hd_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hr_pos : 0 ≤ r := le_trans (le_of_lt hr_lo) hr_ge
  have hr_sq : r_lo ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (le_of_lt hr_lo) hr_ge 2
  have hc_lo : 1 / (2 * ((d : ℝ) + 1)) ≤ c := by
    have h1 : 1 / 2 - (d : ℝ) / (2 * ((d : ℝ) + 1)) = 1 / (2 * ((d : ℝ) + 1)) := by
      field_simp; ring
    simp only [c]; linarith
  have hc_hi : c ≤ 1 / 2 - r_lo ^ 2 := by
    simp only [c]; linarith
  have hdx_nonneg : 0 ≤ dx := sub_nonneg.mpr hx_ball
  have hdy_nonneg : 0 ≤ dy := sub_nonneg.mpr hy_ball
  -- Nonnegativity of every summand in Q:
  have hterm_x : ∀ i : Fin m, 0 ≤ dot (cs.u i) x + hx := by
    intro i
    have h := hx_u i
    rw [normSq_sub, cs.hu_norm i, dot_comm x (cs.u i)] at h
    simp only [hx, c, dx]; linarith
  have hterm_y : ∀ i : Fin m, 0 ≤ dot (cs.u i) y + hy := by
    intro i
    have h := hy_u i
    rw [normSq_sub, cs.hu_norm i, dot_comm y (cs.u i)] at h
    simp only [hy, c, dy]; linarith
  -- Lower bound on Q from distinguished contact i0:
  set Q : ℝ := ∑ i : Fin m, cs.w i * (dot (cs.u i) x + hx) * (dot (cs.u i) y + hy)
  have hQ_ge_i0 : cs.w i0 * (dot (cs.u i0) x + hx) * (dot (cs.u i0) y + hy) ≤ Q :=
    Finset.single_le_sum (f := fun i => cs.w i * (dot (cs.u i) x + hx) * (dot (cs.u i) y + hy))
      (fun i _ => mul_nonneg (mul_nonneg (cs.hw_nonneg i) (hterm_x i)) (hterm_y i))
      (Finset.mem_univ i0)
  have hdot_i0_x : dot (cs.u i0) x = r * x k0 := by
    simp only [dot, hu1]
    have h : ∀ k : Fin d, (if k = k0 then r else 0) * x k = if k = k0 then r * x k0 else 0 := by
      intro k; split_ifs with hk <;> subst_vars <;> ring
    simp_rw [h]; rw [Finset.sum_ite_eq']; simp only [Finset.mem_univ, ↓reduceIte]
  have hdot_i0_y : dot (cs.u i0) y = r * y k0 := by
    simp only [dot, hu1]
    have h : ∀ k : Fin d, (if k = k0 then r else 0) * y k = if k = k0 then r * y k0 else 0 := by
      intro k; split_ifs with hk <;> subst_vars <;> ring
    simp_rw [h]; rw [Finset.sum_ite_eq']; simp only [Finset.mem_univ, ↓reduceIte]
  have hfx : r_lo * xm + 1 / (2 * ((d : ℝ) + 1)) ≤ dot (cs.u i0) x + hx := by
    have hmul_x : r_lo * xm ≤ r * x k0 := mul_le_mul hr_ge hx_cap hxm hr_pos
    rw [hdot_i0_x]; simp only [hx]; linarith
  have hfy : r_lo * xm + 1 / (2 * ((d : ℝ) + 1)) ≤ dot (cs.u i0) y + hy := by
    have hmul_y : r_lo * xm ≤ r * y k0 := mul_le_mul hr_ge hy_cap hxm hr_pos
    rw [hdot_i0_y]; simp only [hy]; linarith
  have hpos_f : 0 ≤ r_lo * xm + 1 / (2 * ((d : ℝ) + 1)) := by positivity
  have hQ_lo : (1 / ((d : ℝ) + 1)) * (r_lo * xm + 1 / (2 * ((d : ℝ) + 1))) ^ 2 ≤ Q := by
    have hprod : (r_lo * xm + 1 / (2 * ((d : ℝ) + 1))) ^ 2 ≤
        (dot (cs.u i0) x + hx) * (dot (cs.u i0) y + hy) := by
      rw [sq]; exact mul_le_mul hfx hfy hpos_f (by linarith)
    calc (1 / ((d : ℝ) + 1)) * (r_lo * xm + 1 / (2 * ((d : ℝ) + 1))) ^ 2
        ≤ cs.w i0 * ((dot (cs.u i0) x + hx) * (dot (cs.u i0) y + hy)) :=
          mul_le_mul hw1 hprod (sq_nonneg _) (cs.hw_nonneg i0)
      _ = cs.w i0 * (dot (cs.u i0) x + hx) * (dot (cs.u i0) y + hy) := by ring
      _ ≤ Q := hQ_ge_i0
  -- Upper bound on Q via weighted_product_identity + trace bound + parallelogram:
  have hQ_id := weighted_product_identity cs x y
  have hnegD : -resForm cs x y ≤ ((d : ℝ) / 2 - ((d : ℝ) + 1) * r_lo ^ 2) / 4 := by
    have h1 := neg_resForm_le cs x y
    have h2 := covariance_trace_bound cs (fun k => x k - y k)
    have htr_nonneg : 0 ≤ (d : ℝ) / 2 - ((d : ℝ) + 1) * r ^ 2 := by
      have : ((d : ℝ) + 1) * r ^ 2 ≤ (d : ℝ) / 2 := by
        have := mul_le_mul_of_nonneg_left hr_jung (le_of_lt hd_pos)
        have hsimp : ((d : ℝ) + 1) * ((d : ℝ) / (2 * ((d : ℝ) + 1))) = (d : ℝ) / 2 := by
          field_simp
        linarith
      linarith
    have htr_le : (d : ℝ) / 2 - ((d : ℝ) + 1) * r ^ 2 ≤ (d : ℝ) / 2 - ((d : ℝ) + 1) * r_lo ^ 2 := by
      have hmul : ((d : ℝ) + 1) * r_lo ^ 2 ≤ ((d : ℝ) + 1) * r ^ 2 :=
        mul_le_mul_of_nonneg_left hr_sq (le_of_lt hd_pos)
      linarith
    have h3 : resForm cs (fun k => x k - y k) (fun k => x k - y k) ≤
        (d : ℝ) / 2 - ((d : ℝ) + 1) * r_lo ^ 2 := by
      calc resForm cs (fun k => x k - y k) (fun k => x k - y k)
          ≤ ((d : ℝ) / 2 - ((d : ℝ) + 1) * r ^ 2) * normSq (fun k => x k - y k) := h2
        _ ≤ ((d : ℝ) / 2 - ((d : ℝ) + 1) * r ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left hxy_diam htr_nonneg
        _ ≤ (d : ℝ) / 2 - ((d : ℝ) + 1) * r_lo ^ 2 := by linarith
    linarith
  have hadd_sq : (2 * xm) ^ 2 ≤ normSq (fun k => x k + y k) := by
    have hsingle : (x k0 + y k0) ^ 2 ≤ normSq (fun k => x k + y k) :=
      Finset.single_le_sum (f := fun k => (x k + y k) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ k0)
    have h2 : (2 * xm) ^ 2 ≤ (x k0 + y k0) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    linarith
  have hdxdy_sum : dx + dy ≤ (d : ℝ) / ((d : ℝ) + 1) - (1 - eps) / 2 - 2 * xm ^ 2 := by
    have hp := parallelogram x y
    have h2r2 : 2 * r ^ 2 ≤ (d : ℝ) / ((d : ℝ) + 1) := by
      have : 2 * ((d : ℝ) / (2 * ((d : ℝ) + 1))) = (d : ℝ) / ((d : ℝ) + 1) := by field_simp
      linarith
    have h4xm : 4 * xm ^ 2 ≤ normSq (fun k => x k + y k) := by
      have : (2 * xm) ^ 2 = 4 * xm ^ 2 := by ring
      linarith
    simp only [dx, dy]; linarith
  have hdxdy_prod : dx * dy / 4 ≤
      (max 0 ((d : ℝ) / ((d : ℝ) + 1) - (1 - eps) / 2 - 2 * xm ^ 2)) ^ 2 / 16 := by
    have hsq_id : (dx + dy) ^ 2 - 4 * (dx * dy) = (dx - dy) ^ 2 := by ring
    have hamgm : 4 * (dx * dy) ≤ (dx + dy) ^ 2 := by linarith [sq_nonneg (dx - dy)]
    have hsum_le : dx + dy ≤ max 0 ((d : ℝ) / ((d : ℝ) + 1) - (1 - eps) / 2 - 2 * xm ^ 2) :=
      hdxdy_sum.trans (le_max_right _ _)
    have hsq : (dx + dy) ^ 2 ≤ (max 0 ((d : ℝ) / ((d : ℝ) + 1) - (1 - eps) / 2 - 2 * xm ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hsum_le 2
    linarith
  have hc_term : c * (1 - normSq (fun k => x k - y k)) / 2 ≤ (1 / 2 - r_lo ^ 2) * eps / 2 := by
    have h1 : 0 ≤ 1 - normSq (fun k => x k - y k) := by linarith
    have h2 : 1 - normSq (fun k => x k - y k) ≤ eps := by linarith
    have h3 : 0 ≤ c := by linarith [hc_lo, show (0 : ℝ) < 1 / (2 * ((d : ℝ) + 1)) by positivity]
    have h4 : 0 ≤ 1 / 2 - r_lo ^ 2 := le_trans h3 hc_hi
    have hmul : c * (1 - normSq (fun k => x k - y k)) ≤ (1 / 2 - r_lo ^ 2) * eps :=
      mul_le_mul hc_hi h2 h1 h4
    linarith
  have hQ_eq : Q = c * (1 - normSq (fun k => x k - y k)) / 2 + dx * dy / 4 - resForm cs x y := by
    exact hQ_id
  dsimp only at hgap
  linarith [hQ_lo, hQ_eq, hnegD, hdxdy_prod, hc_term, hgap]

end

end BorsukCov

end

end Papers.borsuk_d6_d8
