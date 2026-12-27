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

public import Papers.subagging_optimal_k.Part10

/-!
# Underparameterized Optimal Subsample Sizes in Infinite-Ensemble M-Estimator Subagging (Part 11)

Part 11 of 14 of the Lean 4 formalization of Hexagon `2612.01042v1`.
-/

namespace Papers.subagging_optimal_k

@[expose] public section

noncomputable section
open Filter Topology BigOperators Matrix
namespace SolveAll.SubaggingOptimalSubsampleSize

/-- **Abstract Hajek Projection Lower Bound** for any row-permutation-invariant `F(X, z)`!
    Let `μ = E[F]` and `g(x₀, z₀) = E_{X', z'}[F(x₀ :: X', z₀ :: z')] - μ`. Then
    `(n' + 1) * E[g(x₀, z₀)²] ≤ E[F(X, z)²]`. -/
lemma xzE_hajek_lower_bound {n' p : ℕ}
    {F : (Fin (n' + 1) → Fin p → ℝ) → (Fin (n' + 1) → ℝ) → ℝ}
    (hF : XZPolyGrowth (n' + 1) p F)
    (hsymm : ∀ (σ : Equiv.Perm (Fin (n' + 1))) X z, F (X ∘ σ) (z ∘ σ) = F X z) :
    let μ : ℝ := xzE (n' + 1) p F
    let g : (Fin p → ℝ) → ℝ → ℝ := fun x₀ z₀ =>
      xzE n' p (fun X' z' => F (Fin.cons x₀ X') (Fin.cons z₀ z')) - μ
    ((n' + 1 : ℕ) : ℝ) * rnE p (fun x₀ z₀ => (g x₀ z₀) ^ 2) ≤
      xzE (n' + 1) p (fun X z => (F X z) ^ 2) := by
  intro μ g
  have hg_raw :
    RNPolyGrowth p (fun x₀ z₀ => xzE n' p (fun X' z' => F (Fin.cons x₀ X') (Fin.cons z₀ z'))) :=
    rnPolyGrowth_xzE_cons hF
  have hg_rn : RNPolyGrowth p g := rnPolyGrowth_sub hg_raw (rnPolyGrowth_const μ)
  have hg_mean : rnE p g = 0 := by
    have hsub : rnE p g =
      rnE p (fun x₀ z₀ => xzE n' p (fun X' z' => F (Fin.cons x₀ X') (Fin.cons z₀ z'))) - μ := by
      have heq : g = fun x₀ z₀ =>
        xzE n' p (fun X' z' => F (Fin.cons x₀ X') (Fin.cons z₀ z')) + (-1) * μ := by
        ext x₀ z₀; dsimp [g]; ring
      rw [heq, rnE_add hg_raw (rnPolyGrowth_const ((-1) * μ)), rnE_const]; ring
    rw [hsub, ← xzE_cons hF]; dsimp [μ]; ring
  have hg_row : ∀ i : Fin (n' + 1), XZPolyGrowth (n' + 1) p (fun X z => g (X i) (z i)) :=
    fun i => xzPolyGrowth_eval_row hg_rn i
  -- Expectation of `g(X i, z i)` is `0`
  have hEg_i : ∀ i : Fin (n' + 1), xzE (n' + 1) p (fun X z => g (X i) (z i)) = 0 := by
    intro i
    let σ := Equiv.swap (0 : Fin (n' + 1)) i
    have hperm := xzE_perm σ (hg_row 0)
    have hrew :
      (fun (X : Fin (n' + 1) → Fin p → ℝ) (z : Fin (n' + 1) → ℝ) => g ((X ∘ σ) 0) ((z ∘ σ) 0))
        = fun X z => g (X i) (z i) := by ext X z; simp [σ, Equiv.swap_apply_left]
    rw [hrew] at hperm
    rw [hperm, xzE_cons (hg_row 0)]
    have hconst : (fun (x₀ : Fin p → ℝ) (z₀ : ℝ) =>
          xzE n' p (fun X' z' => g ((Fin.cons (α := fun _ => Fin p → ℝ) x₀ X') 0)
            ((Fin.cons (α := fun _ => ℝ) z₀ z') 0))) = g := by
      ext x₀ z₀; simp [xzE_const]
    rw [hconst, hg_mean]
  -- Diagonal `E[g(X i, z i)^2] = rnE p (g^2)`
  have hEg_sq : ∀ i : Fin (n' + 1),
      xzE (n' + 1) p (fun X z => g (X i) (z i) * g (X i) (z i)) =
        rnE p (fun x₀ z₀ => (g x₀ z₀) ^ 2) := by
    intro i
    let σ := Equiv.swap (0 : Fin (n' + 1)) i
    have hperm := xzE_perm σ (xzPolyGrowth_mul (hg_row 0) (hg_row 0))
    have hrew : (fun (X : Fin (n' + 1) → Fin p → ℝ) (z : Fin (n' + 1) → ℝ) =>
          g ((X ∘ σ) 0) ((z ∘ σ) 0) * g ((X ∘ σ) 0) ((z ∘ σ) 0))
        = fun X z => g (X i) (z i) * g (X i) (z i) := by ext X z; simp [σ, Equiv.swap_apply_left]
    rw [hrew] at hperm
    rw [hperm, xzE_cons (xzPolyGrowth_mul (hg_row 0) (hg_row 0))]
    refine congrArg (rnE p) (funext fun x₀ => funext fun z₀ => ?_)
    simp [xzE_const, sq]
  -- Off-diagonal `E[g(X i, z i) * g(X l, z l)] = 0` for `i ≠ l`
  have hEg_ne : ∀ i l : Fin (n' + 1), i ≠ l →
      xzE (n' + 1) p (fun X z => g (X i) (z i) * g (X l) (z l)) = 0 := by
    intro i l hil
    let σ := Equiv.swap (0 : Fin (n' + 1)) i
    have hσl0 : σ l ≠ 0 := by
      intro h0
      have h1 : σ (σ l) = σ 0 := congrArg σ h0
      simp only [σ, Equiv.swap_apply_self, Equiv.swap_apply_left] at h1
      exact hil h1.symm
    let l' : Fin n' := (σ l).pred hσl0
    have hperm := xzE_perm σ (xzPolyGrowth_mul (hg_row 0) (hg_row (σ l)))
    have hrew : (fun (X : Fin (n' + 1) → Fin p → ℝ) (z : Fin (n' + 1) → ℝ) =>
          g ((X ∘ σ) 0) ((z ∘ σ) 0) * g ((X ∘ σ) (σ l)) ((z ∘ σ) (σ l)))
        = fun X z => g (X i) (z i) * g (X l) (z l) := by
      ext X z; simp [σ, Equiv.swap_apply_left]
    rw [hrew] at hperm
    rw [hperm, xzE_cons (xzPolyGrowth_mul (hg_row 0) (hg_row (σ l)))]
    have hinner : ∀ (x₀ : Fin p → ℝ) (z₀ : ℝ),
        xzE n' p (fun X' z' =>
          g ((Fin.cons (α := fun _ => Fin p → ℝ) x₀ X') 0) ((Fin.cons (α := fun _ => ℝ) z₀ z') 0)
            * g ((Fin.cons (α := fun _ => Fin p → ℝ) x₀ X') (σ l)) ((Fin.cons (α :=
              fun _ => ℝ) z₀ z') (σ l)))
          = g x₀ z₀ * xzE n' p (fun X' z' => g (X' l') (z' l')) := by
      intro x₀ z₀
      have hsub : (fun (X' : Fin n' → Fin p → ℝ) (z' : Fin n' → ℝ) =>
            g ((Fin.cons (α := fun _ => Fin p → ℝ) x₀ X') 0) ((Fin.cons (α := fun _ => ℝ) z₀ z') 0)
              * g ((Fin.cons (α := fun _ => Fin p → ℝ) x₀ X') (σ l)) ((Fin.cons (α :=
                fun _ => ℝ) z₀ z') (σ l)))
          = fun X' z' => g x₀ z₀ * g (X' l') (z' l') := by
        ext X' z'
        have hX := Fin.cons_succ (α := fun _ => Fin p → ℝ) x₀ X' l'
        have hz := Fin.cons_succ (α := fun _ => ℝ) z₀ z' l'
        dsimp [l'] at hX hz
        rw [Fin.succ_pred (σ l) hσl0] at hX hz
        simp [hX, hz, l']
      rw [hsub, xzE_const_mul (g x₀ z₀) (xzPolyGrowth_eval_row hg_rn l')]
    have hrew2 : (fun (x₀ : Fin p → ℝ) (z₀ : ℝ) => xzE n' p (fun X' z' =>
            g ((Fin.cons (α := fun _ => Fin p → ℝ) x₀ X') 0) ((Fin.cons (α := fun _ => ℝ) z₀ z') 0)
            * g ((Fin.cons (α := fun _ => Fin p → ℝ) x₀ X') (σ l)) ((Fin.cons (α :=
              fun _ => ℝ) z₀ z') (σ l))))
        = fun x₀ z₀ => xzE n' p (fun X' z' => g (X' l') (z' l')) * g x₀ z₀ := by
      ext x₀ z₀; rw [hinner x₀ z₀]; ring
    rw [hrew2, rnE_const_mul _ hg_rn, hg_mean, mul_zero]
  -- Cross term `E[F * g(X i, z i)] = rnE p (g^2)`
  have hEFg : ∀ i : Fin (n' + 1),
      xzE (n' + 1) p (fun X z => F X z * g (X i) (z i)) = rnE p (fun x₀ z₀ => (g x₀ z₀) ^ 2) := by
    intro i
    let σ := Equiv.swap (0 : Fin (n' + 1)) i
    have hperm := xzE_perm σ (xzPolyGrowth_mul hF (hg_row 0))
    have hrew : (fun (X : Fin (n' + 1) → Fin p → ℝ) (z : Fin (n' + 1) → ℝ) =>
          F (X ∘ σ) (z ∘ σ) * g ((X ∘ σ) 0) ((z ∘ σ) 0))
        = fun X z => F X z * g (X i) (z i) := by
      ext X z; rw [hsymm σ X z]; simp [σ, Equiv.swap_apply_left]
    rw [hrew] at hperm
    rw [hperm, xzE_cons (xzPolyGrowth_mul hF (hg_row 0))]
    have hinner : ∀ (x₀ : Fin p → ℝ) (z₀ : ℝ),
        xzE n' p (fun X' z' => F (Fin.cons x₀ X') (Fin.cons z₀ z')
            * g ((Fin.cons (α := fun _ => Fin p → ℝ) x₀ X') 0) ((Fin.cons (α :=
              fun _ => ℝ) z₀ z') 0))
          = (g x₀ z₀) ^ 2 + μ * g x₀ z₀ := by
      intro x₀ z₀
      have hslice : XZPolyGrowth n' p (fun X' z' => F (Fin.cons x₀ X') (Fin.cons z₀ z')) := by
        rcases hF with ⟨hFc, C, m, hC, hbd⟩
        have harg : Continuous (fun q : (Fin n' → Fin p → ℝ) × (Fin n' → ℝ) =>
            (Fin.cons (α := fun _ => Fin p → ℝ) x₀ q.1, Fin.cons (α := fun _ => ℝ) z₀ q.2)) :=
          (continuous_fin_cons continuous_const continuous_fst).prodMk
            (continuous_fin_cons continuous_const continuous_snd)
        refine ⟨(hFc.comp harg).congr (fun _ => rfl),
          C * prodPoly m x₀ * (1 + |z₀|) ^ m, m,
            mul_nonneg (mul_nonneg hC (prodPoly_nonneg m x₀)) (by positivity),
          fun X' z' => ?_⟩
        have h1 := hbd (Fin.cons x₀ X') (Fin.cons z₀ z')
        rw [matProdPoly_cons, prodPoly_cons] at h1; linarith
      have hsub : (fun (X' : Fin n' → Fin p → ℝ) (z' : Fin n' → ℝ) =>
            F (Fin.cons x₀ X') (Fin.cons z₀ z')
              * g ((Fin.cons (α := fun _ => Fin p → ℝ) x₀ X') 0) ((Fin.cons (α :=
                fun _ => ℝ) z₀ z') 0))
          = fun X' z' => g x₀ z₀ * F (Fin.cons x₀ X') (Fin.cons z₀ z') := by
        ext X' z'; simp [mul_comm]
      rw [hsub, xzE_const_mul (g x₀ z₀) hslice]
      dsimp [g]; ring
    have hrew2 :
      (fun (x₀ : Fin p → ℝ) (z₀ : ℝ) => xzE n' p (fun X' z' => F (Fin.cons x₀ X') (Fin.cons z₀ z')
            * g ((Fin.cons (α := fun _ => Fin p → ℝ) x₀ X') 0) ((Fin.cons (α :=
              fun _ => ℝ) z₀ z') 0)))
        = fun x₀ z₀ => (g x₀ z₀) ^ 2 + μ * g x₀ z₀ := by ext x₀ z₀; exact hinner x₀ z₀
    have hsq_rn : RNPolyGrowth p (fun x₀ z₀ => (g x₀ z₀) ^ 2) := by
      have heq : (fun x₀ z₀ => (g x₀ z₀) ^ 2) = fun x₀ z₀ => g x₀ z₀ * g x₀ z₀ := by ext x₀ z₀; ring
      rw [heq]; exact rnPolyGrowth_mul hg_rn hg_rn
    rw [hrew2, rnE_add hsq_rn (rnPolyGrowth_const_mul μ hg_rn), rnE_const_mul μ hg_rn, hg_mean,
      mul_zero, add_zero]
  -- Expand `0 ≤ E[(F - (μ + ∑ i, g_i))²]`
  let S : (Fin (n' + 1) → Fin p → ℝ) → (Fin (n' + 1) → ℝ) → ℝ :=
    fun X z => ∑ i : Fin (n' + 1), g (X i) (z i)
  have hS_pg : XZPolyGrowth (n' + 1) p S :=
    xzPolyGrowth_finset_sum Finset.univ _ (fun i _ => hg_row i)
  have hdiff_pg : XZPolyGrowth (n' + 1) p (fun X z => F X z - (μ + S X z)) :=
    xzPolyGrowth_sub hF (xzPolyGrowth_add (xzPolyGrowth_const μ) hS_pg)
  have hnn := xzE_nonneg (xzPolyGrowth_mul hdiff_pg hdiff_pg) (fun X z => mul_self_nonneg _)
  have hexp : (fun X z => (F X z - (μ + S X z)) * (F X z - (μ + S X z)))
      = fun X z => (F X z) ^ 2 + ((-2 * μ) * F X z) + ((-2) * (F X z * S X z))
          + μ ^ 2 + ((2 * μ) * S X z) + (S X z * S X z) := by
    ext X z; ring
  have hF2_pg : XZPolyGrowth (n' + 1) p (fun X z => (F X z) ^ 2) := by
    have heq : (fun X z => (F X z) ^ 2) = fun X z => F X z * F X z := by ext X z; ring
    rw [heq]; exact xzPolyGrowth_mul hF hF
  have hFS_pg : XZPolyGrowth (n' + 1) p (fun X z => F X z * S X z) := xzPolyGrowth_mul hF hS_pg
  have hSS_pg : XZPolyGrowth (n' + 1) p (fun X z => S X z * S X z) := xzPolyGrowth_mul hS_pg hS_pg
  rw [hexp,
    xzE_add (xzPolyGrowth_add (xzPolyGrowth_add (xzPolyGrowth_add (xzPolyGrowth_add hF2_pg
      (xzPolyGrowth_const_mul (-2 * μ) hF)) (xzPolyGrowth_const_mul (-2) hFS_pg))
      (xzPolyGrowth_const (μ ^ 2))) (xzPolyGrowth_const_mul (2 * μ) hS_pg)) hSS_pg,
    xzE_add (xzPolyGrowth_add (xzPolyGrowth_add (xzPolyGrowth_add hF2_pg
      (xzPolyGrowth_const_mul (-2 * μ) hF)) (xzPolyGrowth_const_mul (-2) hFS_pg))
      (xzPolyGrowth_const (μ ^ 2))) (xzPolyGrowth_const_mul (2 * μ) hS_pg),
    xzE_add (xzPolyGrowth_add (xzPolyGrowth_add hF2_pg
      (xzPolyGrowth_const_mul (-2 * μ) hF)) (xzPolyGrowth_const_mul (-2) hFS_pg))
      (xzPolyGrowth_const (μ ^ 2)),
    xzE_add (xzPolyGrowth_add hF2_pg (xzPolyGrowth_const_mul (-2 *
      μ) hF)) (xzPolyGrowth_const_mul (-2) hFS_pg),
    xzE_add hF2_pg (xzPolyGrowth_const_mul (-2 * μ) hF),
    xzE_const_mul (-2 * μ) hF, xzE_const_mul (-2) hFS_pg, xzE_const,
      xzE_const_mul (2 * μ) hS_pg] at hnn
  have hES : xzE (n' + 1) p S = 0 := by
    rw [xzE_finset_sum Finset.univ _ (fun i _ => hg_row i)]
    simp [hEg_i]
  have hEFS : xzE (n' + 1) p (fun X z => F X z * S X z)
      = ((n' + 1 : ℕ) : ℝ) * rnE p (fun x₀ z₀ => (g x₀ z₀) ^ 2) := by
    have hrew : (fun X z => F X z * S X z) = fun X z =>
      ∑ i : Fin (n' + 1), F X z * g (X i) (z i) := by
      ext X z; dsimp [S]; rw [Finset.mul_sum]
    rw [hrew, xzE_finset_sum Finset.univ _ (fun i _ => xzPolyGrowth_mul hF (hg_row i))]
    simp [hEFg]
  have hESS : xzE (n' + 1) p (fun X z => S X z * S X z)
      = ((n' + 1 : ℕ) : ℝ) * rnE p (fun x₀ z₀ => (g x₀ z₀) ^ 2) := by
    have hrew : (fun X z => S X z * S X z)
        = fun X z => ∑ i : Fin (n' + 1), ∑ l : Fin (n' + 1), g (X i) (z i) * g (X l) (z l) := by
      ext X z; dsimp [S]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ =>
        Finset.mul_sum _ _ _
    rw [hrew, xzE_finset_sum Finset.univ _ (fun i _ => xzPolyGrowth_finset_sum Finset.univ _
      (fun l _ => xzPolyGrowth_mul (hg_row i) (hg_row l)))]
    have hrow : ∀ i : Fin (n' + 1),
        xzE (n' + 1) p (fun X z => ∑ l : Fin (n' + 1), g (X i) (z i) * g (X l) (z l))
          = rnE p (fun x₀ z₀ => (g x₀ z₀) ^ 2) := by
      intro i
      rw [xzE_finset_sum Finset.univ _ (fun l _ => xzPolyGrowth_mul (hg_row i) (hg_row l))]
      rw [Finset.sum_eq_single i (fun l _ hli => hEg_ne i l hli.symm) (fun h =>
        absurd (Finset.mem_univ i) h)]
      exact hEg_sq i
    simp [hrow]
  have hEF : xzE (n' + 1) p F = μ := rfl
  rw [hEF, hES, hEFS, hESS] at hnn
  nlinarith [sq_nonneg μ]

/-- Two `Finset`s of the same cardinality in `Fin m` are mapped onto each other by some
permutation. -/
lemma exists_perm_map_eq {m : ℕ} {A B : Finset (Fin m)} (hcard : A.card = B.card) :
    ∃ σ : Equiv.Perm (Fin m), B.map σ.symm.toEmbedding = A := by
  have h1 : Fintype.card {x : Fin m // x ∈ A} = Fintype.card {x : Fin m // x ∈ B} := by
    simp [hcard]
  have h2 : Fintype.card {x : Fin m // x ∉ A} = Fintype.card {x : Fin m // x ∉ B} := by
    have hA : (Finset.univ.filter (fun x : Fin m => x ∈ A)).card
        + (Finset.univ.filter (fun x : Fin m => x ∉ A)).card = m := by
      simpa using Finset.card_filter_add_card_filter_not (s :=
        (Finset.univ : Finset (Fin m))) (p := fun x => x ∈ A)
    have hB : (Finset.univ.filter (fun x : Fin m => x ∈ B)).card
        + (Finset.univ.filter (fun x : Fin m => x ∉ B)).card = m := by
      simpa using Finset.card_filter_add_card_filter_not (s :=
        (Finset.univ : Finset (Fin m))) (p := fun x => x ∈ B)
    have hfA : Finset.univ.filter (fun x : Fin m => x ∈ A) = A := by ext x; simp
    have hfB : Finset.univ.filter (fun x : Fin m => x ∈ B) = B := by ext x; simp
    rw [hfA] at hA; rw [hfB] at hB
    rw [Fintype.card_subtype, Fintype.card_subtype]
    omega
  let e1 : {x : Fin m // x ∈ A} ≃ {x : Fin m // x ∈ B} := Fintype.equivOfCardEq h1
  let e2 : {x : Fin m // x ∉ A} ≃ {x : Fin m // x ∉ B} := Fintype.equivOfCardEq h2
  let σ : Equiv.Perm (Fin m) :=
    (Equiv.sumCompl (· ∈ A)).symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ B)))
  have hiff : ∀ x : Fin m, σ x ∈ B ↔ x ∈ A := by
    intro x
    by_cases hx : x ∈ A
    · have hσ : σ x = (e1 ⟨x, hx⟩).val := by
        simp [σ, Equiv.sumCompl_symm_apply_of_pos hx]
      rw [hσ]; exact ⟨fun _ => hx, fun _ => (e1 ⟨x, hx⟩).property⟩
    · have hσ : σ x = (e2 ⟨x, hx⟩).val := by
        simp [σ, Equiv.sumCompl_symm_apply_of_neg hx]
      rw [hσ]; exact ⟨fun h => absurd h (e2 ⟨x, hx⟩).property, fun h => absurd h hx⟩
  refine ⟨σ, ?_⟩
  ext x
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (hiff (σ.symm y)).mp (by simpa using hy)
  · intro hx
    exact ⟨σ x, (hiff x).mpr hx, by simp⟩

/-- Lift a permutation of `Fin n'` to a permutation of `Fin (n' + 1)` fixing `0`. -/
def liftPermSucc {n' : ℕ} (τ : Equiv.Perm (Fin n')) : Equiv.Perm (Fin (n' + 1)) where
  toFun := Fin.cases 0 (fun j => (τ j).succ)
  invFun := Fin.cases 0 (fun j => (τ.symm j).succ)
  left_inv := fun i => Fin.cases rfl (fun j => by simp) i
  right_inv := fun i => Fin.cases rfl (fun j => by simp) i

lemma liftPermSucc_cons {n' : ℕ} {β : Type*} (τ : Equiv.Perm (Fin n')) (a : β) (v : Fin n' → β) :
    (Fin.cons (α := fun _ => β) a v) ∘ (liftPermSucc τ) = Fin.cons (α := fun _ => β) a (v ∘ τ) := by
  ext i
  refine Fin.cases rfl (fun j => rfl) i

/-- `baseLearner I` depends only on rows `i ∈ I`. -/
lemma baseLearner_congr_on {n p : ℕ} (I : Finset (Fin n)) {lam : ℝ} (hlam : 0 < lam)
    {X₁ X₂ : Fin n → Fin p → ℝ} {y₁ y₂ : Fin n → ℝ}
    (hX : ∀ i ∈ I, X₁ i = X₂ i) (hy : ∀ i ∈ I, y₁ i = y₂ i) :
    baseLearner I lam X₁ y₁ = baseLearner I lam X₂ y₂ := by
  have hobj : ∀ b : Fin p → ℝ, mEstObj I lam X₁ y₁ b = mEstObj I lam X₂ y₂ b := by
    intro b; unfold mEstObj; congr 1
    refine Finset.sum_congr rfl fun i hi => by rw [hX i hi, hy i hi]
  have hmin : IsMinOn (mEstObj I lam X₁ y₁) Set.univ (baseLearner I lam X₂ y₂) := by
    intro w _
    change mEstObj I lam X₁ y₁ (baseLearner I lam X₂ y₂) ≤ mEstObj I lam X₁ y₁ w
    rw [hobj, hobj]
    exact baseLearner_isMinOn I hlam X₂ y₂ (Set.mem_univ w)
  exact (existsUnique_mEstMin I hlam X₁ y₁).unique (baseLearner_isMinOn I hlam X₁ y₁) hmin

/-- Full-ensemble permutation invariance: `fullEnsemble lam k (X ∘ σ) (y ∘ σ) = fullEnsemble lam k
X y`. -/
lemma fullEnsemble_comp_perm {n p : ℕ} {lam : ℝ} (hlam : 0 < lam) (k : ℕ)
    (σ : Equiv.Perm (Fin n)) (X : Fin n → Fin p → ℝ) (y : Fin n → ℝ) :
    fullEnsemble lam k (X ∘ σ) (y ∘ σ) = fullEnsemble lam k X y := by
  unfold fullEnsemble
  congr 1
  symm
  refine Finset.sum_bij (fun I _ => I.map σ.symm.toEmbedding) ?_ ?_ ?_ ?_
  · intro I hI
    rw [Finset.mem_powersetCard] at hI ⊢
    exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hI.2]⟩
  · intro I _ J _ h
    ext x
    have hmem : σ.symm x ∈ I.map σ.symm.toEmbedding ↔ σ.symm x ∈ J.map σ.symm.toEmbedding := by
      rw [h]
    simpa using hmem
  · intro J hJ
    refine ⟨J.map σ.toEmbedding, ?_, ?_⟩
    · rw [Finset.mem_powersetCard] at hJ ⊢
      exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hJ.2]⟩
    · ext x; simp
  · intro I _
    exact (baseLearner_comp_perm I hlam σ X y).symm

/-- `DataPolyGrowth` for a single coordinate of `baseLearner I lam X (responseVec X θ z) - θ`. -/
lemma dataPolyGrowth_baseErr_coord {n p : ℕ} (I : Finset (Fin n)) {lam : ℝ} (hlam : 0 <
  lam) (j : Fin p) :
    DataPolyGrowth n p (fun X θ z => baseLearner I lam X (responseVec X θ z) j - θ j) := by
  have hcont : Continuous (fun q : (Fin n → Fin p → ℝ) × (Fin p → ℝ) × (Fin n → ℝ) =>
      baseLearner I lam q.1 (responseVec q.1 q.2.1 q.2.2) j - q.2.1 j) :=
    ((continuous_apply j).comp (continuous_baseLearner_triple I hlam)).sub
      ((continuous_apply j).comp (continuous_fst.comp continuous_snd))
  refine ⟨hcont, 1 + (2 / lam) * (2 * (n : ℝ)) + 1, 2, by positivity, fun X θ z => ?_⟩
  have hbL_sq : sqNorm (baseLearner I lam X (responseVec X θ z))
      ≤ (2 / lam) * (2 * (n : ℝ)) * matProdPoly 1 X * prodPoly 1 θ * prodPoly 1 z := by
    have h1 := baseLearner_sqNorm_le I hlam X (responseVec X θ z)
    have h2 := mul_le_mul_of_nonneg_left (sum_abs_responseVec_le I X θ z) (by
      positivity : 0 ≤ 2 / lam)
    linarith
  have hcoord_sq : (baseLearner I lam X (responseVec X θ z) j) ^ 2
      ≤ sqNorm (baseLearner I lam X (responseVec X θ z)) :=
    Finset.single_le_sum (fun l _ => sq_nonneg _) (Finset.mem_univ j)
  have hP12 : matProdPoly 1 X * prodPoly 1 θ * prodPoly 1 z
      ≤ matProdPoly 2 X * prodPoly 2 θ * prodPoly 2 z := by
    have hm12 := mul_le_mul (matProdPoly_mono (by norm_num : 1 ≤ 2) X)
      (prodPoly_mono (by norm_num : 1 ≤ 2) θ) (prodPoly_nonneg 1 θ) (matProdPoly_nonneg 2 X)
    exact mul_le_mul hm12 (prodPoly_mono (by norm_num : 1 ≤ 2) z) (prodPoly_nonneg 1 z)
      (mul_nonneg (matProdPoly_nonneg 2 X) (prodPoly_nonneg 2 θ))
  have hP1 : 1 ≤ matProdPoly 2 X * prodPoly 2 θ * prodPoly 2 z := by
    have hX := one_le_matProdPoly 2 X; have ht := one_le_prodPoly 2 θ; have hz :=
      one_le_prodPoly 2 z
    have h12 : 1 ≤ matProdPoly 2 X * prodPoly 2 θ := by nlinarith
    nlinarith
  have habs_b : |baseLearner I lam X (responseVec X θ z) j|
      ≤ (1 + (2 / lam) * (2 * (n : ℝ))) * matProdPoly 2 X * prodPoly 2 θ * prodPoly 2 z := by
    have hle1 : |baseLearner I lam X (responseVec X θ z) j|
        ≤ 1 + (baseLearner I lam X (responseVec X θ z) j) ^ 2 := by
      have hsq := sq_nonneg (|baseLearner I lam X (responseVec X θ z) j| - 1)
      have habsq := sq_abs (baseLearner I lam X (responseVec X θ z) j)
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hP12 (by positivity : 0 ≤ (2 / lam) * (2 * (n : ℝ)))
    linarith
  have habs_t : |θ j| ≤ matProdPoly 2 X * prodPoly 2 θ * prodPoly 2 z := by
    have ht1 : |θ j| ≤ prodPoly 2 θ :=
      le_trans (abs_apply_le_prodPoly_one θ j) (prodPoly_mono (by norm_num) θ)
    have hX := one_le_matProdPoly 2 X; have hz := one_le_prodPoly 2 z
    have h1 : prodPoly 2 θ ≤ matProdPoly 2 X * prodPoly 2 θ := by nlinarith [prodPoly_nonneg 2 θ]
    have h2 : matProdPoly 2 X * prodPoly 2 θ ≤ matProdPoly 2 X * prodPoly 2 θ * prodPoly 2 z := by
      nlinarith [mul_nonneg (matProdPoly_nonneg 2 X) (prodPoly_nonneg 2 θ)]
    linarith
  exact le_trans (abs_sub _ _) (by linarith)

/-- `DataPolyGrowth` for a single coordinate of `fullEnsemble lam k X (responseVec X θ z) - θ`. -/
lemma dataPolyGrowth_fullErr_coord {n p : ℕ} {lam : ℝ} (hlam : 0 < lam) (k : ℕ) (hk : k ≤
  n) (j : Fin p) :
    DataPolyGrowth n p (fun X θ z => fullEnsemble lam k X (responseVec X θ z) j - θ j) := by
  have hch_pos : (0 : ℝ) < (Nat.choose n k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  have hcard : ((Finset.univ : Finset (Fin n)).powersetCard k).card = Nat.choose n k := by
    simp
  have hrew : (fun (X : Fin n → Fin p → ℝ) (θ : Fin p → ℝ) (z : Fin n → ℝ) =>
        fullEnsemble lam k X (responseVec X θ z) j - θ j)
      = fun X θ z => (Nat.choose n k : ℝ)⁻¹ *
          ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            (baseLearner I lam X (responseVec X θ z) j - θ j) := by
    ext X θ z
    unfold fullEnsemble
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Finset.sum_sub_distrib,
      Finset.sum_const, hcard, nsmul_eq_mul]
    field_simp [hch_pos.ne']
  rw [hrew]
  exact dataPolyGrowth_const_mul _ (dataPolyGrowth_finset_sum _ _ fun I _ =>
    dataPolyGrowth_baseErr_coord I hlam j)

lemma xzPolyGrowth_of_dataPolyGrowth {n p : ℕ}
    {f : (Fin n → Fin p → ℝ) → (Fin p → ℝ) → (Fin n → ℝ) → ℝ}
    (hf : DataPolyGrowth n p f) (θ : Fin p → ℝ) :
    XZPolyGrowth n p (fun X z => f X θ z) := by
  rcases hf with ⟨hfc, C, m, hC, hbd⟩
  have harg : Continuous (fun q : (Fin n → Fin p → ℝ) × (Fin n → ℝ) => (q.1, θ, q.2)) :=
    continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
  refine ⟨(hfc.comp harg).congr (fun _ => rfl),
    C * prodPoly m θ, m, mul_nonneg hC (prodPoly_nonneg m θ), fun X z => ?_⟩
  have h1 := hbd X θ z; linarith

/-- Cardinality of `k`-subsets of `Fin (n' + 1)` containing `0` is `Nat.choose n' (k - 1)` for `1
≤ k`. -/
lemma card_powersetCard_mem_zero {n' k : ℕ} (hk1 : 1 ≤ k) :
    (((Finset.univ : Finset (Fin (n' + 1))).powersetCard k).filter (fun I =>
      (0 : Fin (n' + 1)) ∈ I)).card
      = Nat.choose n' (k - 1) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hbij : (((Finset.univ : Finset (Fin (n' + 1))).powersetCard (k' + 1)).filter
        (fun I => (0 : Fin (n' + 1)) ∈ I)).card
      = ((Finset.univ : Finset (Fin n')).powersetCard k').card := by
    refine Finset.card_bij (fun I _ =>
      (Finset.univ : Finset (Fin n')).filter (fun j => j.succ ∈ I)) ?_ ?_ ?_
    · intro I hI
      rcases Finset.mem_filter.mp hI with ⟨hIp, h0I⟩
      rw [Finset.mem_powersetCard] at hIp ⊢
      refine ⟨Finset.subset_univ _, ?_⟩
      have hcard_er : (I.erase 0).card = k' := by rw [Finset.card_erase_of_mem h0I, hIp.2]; omega
      rw [← hcard_er]
      refine Finset.card_bij (fun j _ => j.succ) ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, (Finset.mem_filter.mp hj).2⟩
      · intro a _ b _ h; exact Fin.succ_injective _ h
      · intro i hi
        rcases Finset.mem_erase.mp hi with ⟨hi0, hiI⟩
        obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero hi0
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hiI⟩, rfl⟩
    · intro I hI J hJ heq
      have h0I : (0 : Fin (n' + 1)) ∈ I := (Finset.mem_filter.mp hI).2
      have h0J : (0 : Fin (n' + 1)) ∈ J := (Finset.mem_filter.mp hJ).2
      ext x
      refine Fin.cases ?_ (fun j => ?_) x
      · exact ⟨fun _ => h0J, fun _ => h0I⟩
      · have hmem : j ∈ Finset.univ.filter (fun l : Fin n' => l.succ ∈ I)
            ↔ j ∈ Finset.univ.filter (fun l : Fin n' => l.succ ∈ J) := by rw [heq]
        simpa using hmem
    · intro J hJ
      rw [Finset.mem_powersetCard] at hJ
      let I : Finset (Fin (n' + 1)) := insert 0 (J.map ⟨Fin.succ, Fin.succ_injective n'⟩)
      have h0not : (0 : Fin (n' + 1)) ∉ J.map ⟨Fin.succ, Fin.succ_injective n'⟩ := by
        simp [Fin.succ_ne_zero]
      refine ⟨I, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
          Finset.mem_insert_self 0 _⟩
        dsimp [I]; rw [Finset.card_insert_of_notMem h0not, Finset.card_map, hJ.2]
      · ext j; simp [I, Fin.succ_ne_zero]
  rw [hbij]; simp

/-- Conditional expectation of the full-ensemble error given `θ`. -/
def part2EBar (n' p k : ℕ) (lam : ℝ) (θ : Fin p → ℝ) : Fin p → ℝ :=
  fun j => xzE (n' + 1) p (fun X z => fullEnsemble lam k X (responseVec X θ z) j - θ j)

/-- Centered first-order Hajek projection of `fullEnsemble` onto sample `0` given `θ`. -/
def part2W1 (n' p k : ℕ) (lam : ℝ) (x₀ : Fin p → ℝ) (z₀ : ℝ) (θ : Fin p → ℝ) : Fin p → ℝ :=
  fun j =>
    xzE n' p (fun X' z' =>
      fullEnsemble lam k (Fin.cons x₀ X') (responseVec (Fin.cons x₀ X') θ (Fin.cons z₀ z')) j - θ j)
    - part2EBar n' p k lam θ j

/-- Centered first-order Hajek projection of `baseLearner (firstK (n'+1) k)` onto sample `0` given
`θ`. -/
def part2V1 (n' p k : ℕ) (lam : ℝ) (x₀ : Fin p → ℝ) (z₀ : ℝ) (θ : Fin p → ℝ) : Fin p → ℝ :=
  fun j =>
    xzE n' p (fun X' z' =>
      baseLearner (firstK (n' +
        1) k) lam (Fin.cons x₀ X') (responseVec (Fin.cons x₀ X') θ (Fin.cons z₀ z')) j - θ j)
    - part2EBar n' p k lam θ j

/-- Helper: `XZPolyGrowth` of a head-sample slice of `baseLearner I` error coordinate. -/
lemma xzPolyGrowth_baseErr_slice {n' p : ℕ} (I : Finset (Fin (n' + 1))) {lam : ℝ} (hlam : 0 < lam)
    (x₀ : Fin p → ℝ) (z₀ : ℝ) (θ : Fin p → ℝ) (j : Fin p) :
    XZPolyGrowth n' p (fun X' z' =>
      baseLearner I lam (Fin.cons x₀ X') (responseVec (Fin.cons x₀ X') θ (Fin.cons z₀ z')) j -
        θ j) := by
  rcases xzPolyGrowth_of_dataPolyGrowth (dataPolyGrowth_baseErr_coord I hlam j) θ with ⟨hc, C, m,
    hC, hbd⟩
  have harg : Continuous (fun q : (Fin n' → Fin p → ℝ) × (Fin n' → ℝ) =>
      (Fin.cons (α := fun _ => Fin p → ℝ) x₀ q.1, Fin.cons (α := fun _ => ℝ) z₀ q.2)) :=
    (continuous_fin_cons continuous_const continuous_fst).prodMk
      (continuous_fin_cons continuous_const continuous_snd)
  refine ⟨(hc.comp harg).congr (fun _ => rfl),
    C * prodPoly m x₀ * (1 + |z₀|) ^ m, m, mul_nonneg (mul_nonneg hC (prodPoly_nonneg m x₀)) (by
      positivity),
    fun X' z' => ?_⟩
  have h1 := hbd (Fin.cons x₀ X') (Fin.cons z₀ z')
  dsimp only at h1 ⊢
  rw [matProdPoly_cons, prodPoly_cons] at h1
  linarith

/-- Hajek projection proportionality: `part2W1 = (k / (n' + 1)) • part2V1`. -/
lemma part2W1_eq_ratio_mul_part2V1 {n' p k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n' + 1)
    {lam : ℝ} (hlam : 0 < lam) (x₀ : Fin p → ℝ) (z₀ : ℝ) (θ : Fin p → ℝ) (j : Fin p) :
    part2W1 n' p k lam x₀ z₀ θ j = ((k : ℝ) / ((n' + 1 : ℕ) : ℝ)) * part2V1 n' p k lam x₀ z₀ θ j :=
      by
  let I0 : Finset (Fin (n' + 1)) := firstK (n' + 1) k
  have h0I0 : (0 : Fin (n' + 1)) ∈ I0 := by simp [I0, firstK]; omega
  have hch_pos : (0 : ℝ) < (Nat.choose (n' + 1) k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  have hn_pos_r : (0 : ℝ) < ((n' + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcard_all : ((Finset.univ : Finset (Fin (n' + 1))).powersetCard k).card =
    Nat.choose (n' + 1) k := by simp
  -- Every `k`-subset `I` has the same full expectation as `I0`
  have hbase_same_mean : ∀ I ∈ (Finset.univ : Finset (Fin (n' + 1))).powersetCard k,
      xzE (n' + 1) p (fun X z => baseLearner I lam X (responseVec X θ z) j - θ j)
        = xzE (n' + 1) p (fun X z => baseLearner I0 lam X (responseVec X θ z) j - θ j) := by
    intro I hI
    have hcard_eq : I.card = I0.card := by
      rw [(Finset.mem_powersetCard.mp hI).2, card_firstK hkn]
    obtain ⟨σ, hσ⟩ := exists_perm_map_eq hcard_eq
    have hperm :=
      xzE_perm σ (xzPolyGrowth_of_dataPolyGrowth (dataPolyGrowth_baseErr_coord I hlam j) θ)
    have hrew : (fun (X : Fin (n' + 1) → Fin p → ℝ) (z : Fin (n' + 1) → ℝ) =>
          baseLearner I lam (X ∘ σ) (responseVec (X ∘ σ) θ (z ∘ σ)) j - θ j)
        = fun X z => baseLearner I0 lam X (responseVec X θ z) j - θ j := by
      ext X z
      have hresp : responseVec (X ∘ σ) θ (z ∘ σ) = (responseVec X θ z) ∘ σ := by ext l; rfl
      rw [hresp]
      have hbl := baseLearner_comp_perm I0 hlam σ X (responseVec X θ z)
      rw [hσ] at hbl
      rw [hbl]
    rw [hrew] at hperm
    exact hperm.symm
  -- Hence `part2EBar = xzE (n'+1) p (baseLearner I0 err)`
  have heBar_eq_I0 : part2EBar n' p k lam θ j
      = xzE (n' + 1) p (fun X z => baseLearner I0 lam X (responseVec X θ z) j - θ j) := by
    unfold part2EBar
    have hrew : (fun (X : Fin (n' + 1) → Fin p → ℝ) (z : Fin (n' + 1) → ℝ) =>
          fullEnsemble lam k X (responseVec X θ z) j - θ j)
        = fun X z => (Nat.choose (n' + 1) k : ℝ)⁻¹ *
            ∑ I ∈ (Finset.univ : Finset (Fin (n' + 1))).powersetCard k,
              (baseLearner I lam X (responseVec X θ z) j - θ j) := by
      ext X z; unfold fullEnsemble
      simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Finset.sum_sub_distrib,
        Finset.sum_const, hcard_all, nsmul_eq_mul]
      field_simp [hch_pos.ne']
    rw [hrew, xzE_const_mul _ (xzPolyGrowth_finset_sum _ _ fun I _ =>
      xzPolyGrowth_of_dataPolyGrowth (dataPolyGrowth_baseErr_coord I hlam j) θ),
      xzE_finset_sum _ _ fun I _ =>
        xzPolyGrowth_of_dataPolyGrowth (dataPolyGrowth_baseErr_coord I hlam j) θ]
    rw [Finset.sum_congr rfl hbase_same_mean, Finset.sum_const, hcard_all, nsmul_eq_mul]
    field_simp [hch_pos.ne']
  -- Case A: `0 ∈ I`
  have hcase_in : ∀ I ∈ (Finset.univ : Finset (Fin (n' + 1))).powersetCard k,
    (0 : Fin (n' + 1)) ∈ I →
      xzE n' p (fun X' z' =>
        baseLearner I lam (Fin.cons x₀ X') (responseVec (Fin.cons x₀ X') θ (Fin.cons z₀ z')) j -
        θ j)
        = part2V1 n' p k lam x₀ z₀ θ j + part2EBar n' p k lam θ j := by
    intro I hI h0I
    let A : Finset (Fin n') := Finset.univ.filter (fun l => l.succ ∈ I)
    let B : Finset (Fin n') := Finset.univ.filter (fun l => l.succ ∈ I0)
    have hcardAB : A.card = B.card := by
      have hA : A.card = (I.erase 0).card := by
        refine Finset.card_bij (fun l _ => l.succ) ?_ (fun a _ b _ h => Fin.succ_injective _ h) ?_
        · intro l hl; exact Finset.mem_erase.mpr ⟨Fin.succ_ne_zero l, (Finset.mem_filter.mp hl).2⟩
        · intro i hi
          rcases Finset.mem_erase.mp hi with ⟨hi0, hiI⟩
          obtain ⟨l, rfl⟩ := Fin.eq_succ_of_ne_zero hi0
          exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hiI⟩, rfl⟩
      have hB : B.card = (I0.erase 0).card := by
        refine Finset.card_bij (fun l _ => l.succ) ?_ (fun a _ b _ h => Fin.succ_injective _ h) ?_
        · intro l hl; exact Finset.mem_erase.mpr ⟨Fin.succ_ne_zero l, (Finset.mem_filter.mp hl).2⟩
        · intro i hi
          rcases Finset.mem_erase.mp hi with ⟨hi0, hiI0⟩
          obtain ⟨l, rfl⟩ := Fin.eq_succ_of_ne_zero hi0
          exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hiI0⟩, rfl⟩
      rw [hA, hB, Finset.card_erase_of_mem h0I, Finset.card_erase_of_mem h0I0,
        (Finset.mem_powersetCard.mp hI).2, card_firstK hkn]
    obtain ⟨τ, hτ⟩ := exists_perm_map_eq hcardAB
    let σ : Equiv.Perm (Fin (n' + 1)) := liftPermSucc τ
    have hσ_map : I0.map σ.symm.toEmbedding = I := by
      ext x
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      refine Fin.cases ?_ (fun l => ?_) x
      · constructor
        · rintro _; exact h0I
        · intro _; exact ⟨0, h0I0, rfl⟩
      · have hmem : l ∈ B.map τ.symm.toEmbedding ↔ l ∈ A := by rw [hτ]
        simp only [Finset.mem_map, Equiv.coe_toEmbedding, A, B, Finset.mem_filter, Finset.mem_univ,
          true_and] at hmem
        constructor
        · rintro ⟨y, hyI0, hy_eq⟩
          have hy_ne : y ≠ 0 := by
            intro hy0; subst hy0
            have : (0 : Fin (n' + 1)) = l.succ := hy_eq
            exact Fin.succ_ne_zero l this.symm
          obtain ⟨r, rfl⟩ := Fin.eq_succ_of_ne_zero hy_ne
          have hτr : τ.symm r = l := Fin.succ_injective _ hy_eq
          exact hmem.mp ⟨r, hyI0, hτr⟩
        · intro hlI
          rcases hmem.mpr hlI with ⟨r, hrI0, hτr⟩
          refine ⟨r.succ, hrI0, ?_⟩
          change (τ.symm r).succ = l.succ; rw [hτr]
    have hperm := xzE_perm τ (xzPolyGrowth_baseErr_slice I hlam x₀ z₀ θ j)
    have hrew : (fun (X' : Fin n' → Fin p → ℝ) (z' : Fin n' → ℝ) =>
          baseLearner I lam (Fin.cons x₀ (X' ∘ τ))
            (responseVec (Fin.cons x₀ (X' ∘ τ)) θ (Fin.cons z₀ (z' ∘ τ))) j - θ j)
        = fun X' z' =>
          baseLearner I0 lam (Fin.cons x₀ X') (responseVec (Fin.cons x₀ X') θ (Fin.cons z₀ z')) j -
            θ j := by
      ext X' z'
      have hX : Fin.cons (α := fun _ => Fin p → ℝ) x₀ (X' ∘ τ)
          = (Fin.cons (α := fun _ => Fin p → ℝ) x₀ X') ∘ σ :=
        (liftPermSucc_cons τ x₀ X').symm
      have hz : Fin.cons (α := fun _ => ℝ) z₀ (z' ∘ τ)
          = (Fin.cons (α := fun _ => ℝ) z₀ z') ∘ σ :=
        (liftPermSucc_cons τ z₀ z').symm
      rw [hX, hz]
      have hresp : responseVec ((Fin.cons x₀ X') ∘ σ) θ ((Fin.cons z₀ z') ∘ σ)
          = (responseVec (Fin.cons x₀ X') θ (Fin.cons z₀ z')) ∘ σ := by ext l; rfl
      rw [hresp]
      have hbl :=
        baseLearner_comp_perm I0 hlam σ (Fin.cons x₀ X')
        (responseVec (Fin.cons x₀ X') θ (Fin.cons z₀ z'))
      rw [hσ_map] at hbl
      rw [hbl]
    rw [hrew] at hperm
    unfold part2V1; dsimp only [I0] at hperm ⊢; linarith
  -- Case B: `0 ∉ I`
  have hcase_out : ∀ I ∈ (Finset.univ : Finset (Fin (n' + 1))).powersetCard k,
    (0 : Fin (n' + 1)) ∉ I →
      xzE n' p (fun X' z' =>
        baseLearner I lam (Fin.cons x₀ X') (responseVec (Fin.cons x₀ X') θ (Fin.cons z₀ z')) j -
        θ j)
        = part2EBar n' p k lam θ j := by
    intro I hI h0I
    have hindep : ∀ (a : Fin p → ℝ) (b : ℝ) (X' : Fin n' → Fin p → ℝ) (z' : Fin n' → ℝ),
        baseLearner I lam (Fin.cons a X') (responseVec (Fin.cons a X') θ (Fin.cons b z')) j - θ j
          = baseLearner I lam (Fin.cons 0 X') (responseVec (Fin.cons 0 X') θ (Fin.cons 0 z')) j -
            θ j := by
      intro a b X' z'
      have hXeq : ∀ i ∈ I,
        Fin.cons (α := fun _ => Fin p → ℝ) a X' i = Fin.cons (α := fun _ => Fin p → ℝ) 0 X' i := by
        intro i hi
        have hi0 : i ≠ 0 := fun h => h0I (h ▸ hi)
        have h1 := Fin.cons_succ (α := fun _ => Fin p → ℝ) a X' (i.pred hi0)
        have h2 := Fin.cons_succ (α := fun _ => Fin p → ℝ) 0 X' (i.pred hi0)
        rw [Fin.succ_pred i hi0] at h1 h2; rw [h1, h2]
      have hyeq : ∀ i ∈ I, responseVec (Fin.cons a X') θ (Fin.cons b z') i
          = responseVec (Fin.cons 0 X') θ (Fin.cons 0 z') i := by
        intro i hi
        have hi0 : i ≠ 0 := fun h => h0I (h ▸ hi)
        unfold responseVec
        have hz1 := Fin.cons_succ (α := fun _ => ℝ) b z' (i.pred hi0)
        have hz2 := Fin.cons_succ (α := fun _ => ℝ) 0 z' (i.pred hi0)
        rw [Fin.succ_pred i hi0] at hz1 hz2
        rw [hXeq i hi, hz1, hz2]
      rw [baseLearner_congr_on I hlam hXeq hyeq]
    have hcons :=
      xzE_cons (xzPolyGrowth_of_dataPolyGrowth (dataPolyGrowth_baseErr_coord I hlam j) θ)
    have hrew : (fun (a : Fin p → ℝ) (b : ℝ) =>
          xzE n' p (fun X' z' =>
            baseLearner I lam (Fin.cons a X') (responseVec (Fin.cons a X') θ (Fin.cons b z')) j -
            θ j))
        = fun _ _ => xzE n' p (fun X' z' =>
            baseLearner I lam (Fin.cons 0 X') (responseVec (Fin.cons 0 X') θ (Fin.cons 0 z')) j -
              θ j) := by
      ext a b; congr 1; funext X' z'; exact hindep a b X' z'
    rw [hrew, rnE_const] at hcons
    have hcur : xzE n' p (fun X' z' =>
          baseLearner I lam (Fin.cons x₀ X') (responseVec (Fin.cons x₀ X') θ (Fin.cons z₀ z')) j -
            θ j)
        = xzE n' p (fun X' z' =>
          baseLearner I lam (Fin.cons 0 X') (responseVec (Fin.cons 0 X') θ (Fin.cons 0 z')) j -
            θ j) := by
      congr 1; funext X' z'; exact hindep x₀ z₀ X' z'
    rw [hcur, ← hcons, hbase_same_mean I hI, ← heBar_eq_I0]
  -- Combine Case A & Case B
  have hfull_rew : (fun (X' : Fin n' → Fin p → ℝ) (z' : Fin n' → ℝ) =>
        fullEnsemble lam k (Fin.cons x₀ X') (responseVec (Fin.cons x₀ X') θ (Fin.cons z₀ z')) j -
          θ j)
      = fun X' z' => (Nat.choose (n' + 1) k : ℝ)⁻¹ *
          ∑ I ∈ (Finset.univ : Finset (Fin (n' + 1))).powersetCard k,
            (baseLearner I lam (Fin.cons x₀ X') (responseVec (Fin.cons x₀ X') θ (Fin.cons z₀ z')) j
              - θ j) := by
    ext X' z'; unfold fullEnsemble
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Finset.sum_sub_distrib,
      Finset.sum_const, hcard_all, nsmul_eq_mul]
    field_simp [hch_pos.ne']
  unfold part2W1
  rw [hfull_rew,
    xzE_const_mul _ (xzPolyGrowth_finset_sum _ _ fun I _ =>
    xzPolyGrowth_baseErr_slice I hlam x₀ z₀ θ j),
    xzE_finset_sum _ _ fun I _ => xzPolyGrowth_baseErr_slice I hlam x₀ z₀ θ j]
  let SAll := (Finset.univ : Finset (Fin (n' + 1))).powersetCard k
  let SIn := SAll.filter (fun I => (0 : Fin (n' + 1)) ∈ I)
  let SOut := SAll.filter (fun I => (0 : Fin (n' + 1)) ∉ I)
  have hsplit : ∑ I ∈ SAll, xzE n' p (fun X' z' =>
        baseLearner I lam (Fin.cons x₀ X') (responseVec (Fin.cons x₀ X') θ (Fin.cons z₀ z')) j -
          θ j)
      = (∑ I ∈ SIn, xzE n' p (fun X' z' =>
            baseLearner I lam (Fin.cons x₀ X') (responseVec (Fin.cons x₀ X') θ (Fin.cons z₀ z')) j
              - θ j))
        + ∑ I ∈ SOut, xzE n' p (fun X' z' =>
            baseLearner I lam (Fin.cons x₀ X') (responseVec (Fin.cons x₀ X') θ (Fin.cons z₀ z')) j
              - θ j) :=
    (Finset.sum_filter_add_sum_filter_not SAll (fun I => (0 : Fin (n' + 1)) ∈ I) _).symm
  have hsumIn : ∑ I ∈ SIn, xzE n' p (fun X' z' =>
        baseLearner I lam (Fin.cons x₀ X') (responseVec (Fin.cons x₀ X') θ (Fin.cons z₀ z')) j -
          θ j)
      = (SIn.card : ℝ) * (part2V1 n' p k lam x₀ z₀ θ j + part2EBar n' p k lam θ j) := by
    rw [Finset.sum_congr rfl fun I hI => by
      rcases Finset.mem_filter.mp hI with ⟨hIa, h0I⟩
      exact hcase_in I hIa h0I, Finset.sum_const, nsmul_eq_mul]
  have hsumOut : ∑ I ∈ SOut, xzE n' p (fun X' z' =>
        baseLearner I lam (Fin.cons x₀ X') (responseVec (Fin.cons x₀ X') θ (Fin.cons z₀ z')) j -
          θ j)
      = (SOut.card : ℝ) * part2EBar n' p k lam θ j := by
    rw [Finset.sum_congr rfl fun I hI => by
      rcases Finset.mem_filter.mp hI with ⟨hIa, h0I⟩
      exact hcase_out I hIa h0I, Finset.sum_const, nsmul_eq_mul]
  have hcard_sum : (SIn.card : ℝ) + (SOut.card : ℝ) = (Nat.choose (n' + 1) k : ℝ) := by
    have hnat : SIn.card + SOut.card = Nat.choose (n' + 1) k := by
      have := Finset.card_filter_add_card_filter_not (s := SAll) (p :=
        fun I => (0 : Fin (n' + 1)) ∈ I)
      simpa [SIn, SOut, SAll] using this
    exact_mod_cast hnat
  have hcard_in : (SIn.card : ℝ) = (Nat.choose n' (k - 1) : ℝ) := by
    exact_mod_cast card_powersetCard_mem_zero (n' := n') hk1
  have hratio_ch : (Nat.choose n' (k - 1) : ℝ) / (Nat.choose (n' + 1) k : ℝ)
      = (k : ℝ) / ((n' + 1 : ℕ) : ℝ) := by
    have hnat : (n' + 1) * Nat.choose n' (k - 1) = Nat.choose (n' + 1) k * k := by
      have h := Nat.add_one_mul_choose_eq n' (k - 1)
      have hksub : (k - 1) + 1 = k := by omega
      rw [hksub] at h
      exact h
    have hreal : ((n' + 1 : ℕ) : ℝ) * (Nat.choose n' (k - 1) : ℝ)
        = (Nat.choose (n' + 1) k : ℝ) * (k : ℝ) := by exact_mod_cast hnat
    rw [div_eq_div_iff hch_pos.ne' hn_pos_r.ne']
    linarith
  change (Nat.choose (n' + 1) k : ℝ)⁻¹ * ∑ I ∈ SAll, xzE n' p (fun X' z' =>
        baseLearner I lam (Fin.cons x₀ X') (responseVec (Fin.cons x₀ X') θ (Fin.cons z₀ z')) j -
          θ j)
      - part2EBar n' p k lam θ j = (k : ℝ) / ((n' + 1 : ℕ) : ℝ) * part2V1 n' p k lam x₀ z₀ θ j
  rw [hsplit, hsumIn, hsumOut]
  have hstep : (Nat.choose (n' + 1) k : ℝ)⁻¹
        * ((SIn.card : ℝ) * (part2V1 n' p k lam x₀ z₀ θ j + part2EBar n' p k lam θ j)
          + (SOut.card : ℝ) * part2EBar n' p k lam θ j) - part2EBar n' p k lam θ j
      = ((SIn.card : ℝ) / (Nat.choose (n' + 1) k : ℝ)) * part2V1 n' p k lam x₀ z₀ θ j := by
    have hcomb : (SIn.card : ℝ) * (part2V1 n' p k lam x₀ z₀ θ j + part2EBar n' p k lam θ j)
          + (SOut.card : ℝ) * part2EBar n' p k lam θ j
        = (SIn.card : ℝ) * part2V1 n' p k lam x₀ z₀ θ j
          + ((SIn.card : ℝ) + (SOut.card : ℝ)) * part2EBar n' p k lam θ j := by ring
    rw [hcomb, hcard_sum]
    field_simp [hch_pos.ne']
    ring
  rw [hstep, hcard_in, hratio_ch]

/-- Parametric `PolyGrowth` for `part2EBar`. -/
lemma polyGrowth_part2EBar {n' p k : ℕ} (hkn : k ≤ n' + 1) {lam : ℝ} (hlam : 0 < lam) (j : Fin p) :
    PolyGrowth p (fun θ => part2EBar n' p k lam θ j) := by
  rcases dataPolyGrowth_fullErr_coord (n := n' + 1) (p := p) hlam k hkn j with ⟨hc, C, m, hC, hbd⟩
  have harg : Continuous (fun q : (Fin p → ℝ) × (Fin (n' + 1) → Fin p → ℝ) × (Fin (n' + 1) → ℝ) =>
      (q.2.1, q.1, q.2.2)) :=
    (continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  have hG := continuous_xzE_param (n := n' + 1) (p := p)
    (F := fun q : (Fin p → ℝ) × (Fin (n' + 1) → Fin p → ℝ) × (Fin (n' + 1) → ℝ) =>
      fullEnsemble lam k q.2.1 (responseVec q.2.1 q.1 q.2.2) j - q.1 j)
    (B := fun θ => C * prodPoly m θ) (m := m)
    ((hc.comp harg).congr fun _ => rfl)
    (continuous_const.mul (continuous_prodPoly m))
    (fun θ => mul_nonneg hC (prodPoly_nonneg m θ))
    (fun θ X z => by have h1 := hbd X θ z; dsimp only at h1 ⊢; linarith)
  rcases hG.2 with ⟨K, hK, hKbd⟩
  refine ⟨hG.1, K * C, m, mul_nonneg hK hC, fun θ => ?_⟩
  have h1 := hKbd θ; dsimp only [part2EBar] at h1 ⊢; linarith

/-- Joint continuity and polynomial growth of `(θ, x₀, z₀) ↦ part2V1 n' p k lam x₀ z₀ θ j`. -/
lemma polyGrowth_part2V1_joint {n' p k : ℕ} (hkn : k ≤
  n' + 1) {lam : ℝ} (hlam : 0 < lam) (j : Fin p) :
    Continuous (fun q : (Fin p → ℝ) × (Fin p → ℝ) × ℝ => part2V1 n' p k lam q.2.1 q.2.2 q.1 j) ∧
    ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ θ x₀ z₀,
      |part2V1 n' p k lam x₀ z₀ θ j| ≤ C * prodPoly m θ * prodPoly m x₀ * (1 + |z₀|) ^ m := by
  let I0 : Finset (Fin (n' + 1)) := firstK (n' + 1) k
  rcases dataPolyGrowth_baseErr_coord I0 hlam j with ⟨hc, C1, m1, hC1, hbd1⟩
  have harg :
    Continuous (fun q : ((Fin p → ℝ) × (Fin p → ℝ) × ℝ) × (Fin n' → Fin p → ℝ) × (Fin n' → ℝ) =>
      (Fin.cons (α := fun _ => Fin p → ℝ) q.1.2.1 q.2.1, q.1.1,
        Fin.cons (α := fun _ => ℝ) q.1.2.2 q.2.2)) :=
    (continuous_fin_cons (continuous_fst.comp (continuous_snd.comp continuous_fst))
      (continuous_fst.comp continuous_snd)).prodMk
      ((continuous_fst.comp continuous_fst).prodMk
        (continuous_fin_cons (continuous_snd.comp (continuous_snd.comp continuous_fst))
          (continuous_snd.comp continuous_snd)))
  have hG := continuous_xzE_param (n := n') (p := p)
    (F := fun q : ((Fin p → ℝ) × (Fin p → ℝ) × ℝ) × (Fin n' → Fin p → ℝ) × (Fin n' → ℝ) =>
      baseLearner I0 lam (Fin.cons q.1.2.1 q.2.1)
        (responseVec (Fin.cons q.1.2.1 q.2.1) q.1.1 (Fin.cons q.1.2.2 q.2.2)) j - q.1.1 j)
    (B := fun q : (Fin p → ℝ) × (Fin p → ℝ) × ℝ =>
      C1 * prodPoly m1 q.1 * prodPoly m1 q.2.1 * (1 + |q.2.2|) ^ m1)
    (m := m1)
    ((hc.comp harg).congr fun _ => rfl)
    (((continuous_const.mul ((continuous_prodPoly m1).comp continuous_fst)).mul
      ((continuous_prodPoly m1).comp (continuous_fst.comp continuous_snd))).mul
      ((continuous_const.add (continuous_abs.comp (continuous_snd.comp continuous_snd))).pow m1))
    (fun q =>
      mul_nonneg (mul_nonneg (mul_nonneg hC1 (prodPoly_nonneg m1 q.1)) (prodPoly_nonneg m1 q.2.1))
      (by positivity))
    (fun q X' z' => by
      have h1 := hbd1 (Fin.cons q.2.1 X') q.1 (Fin.cons q.2.2 z')
      dsimp only at h1 ⊢
      rw [matProdPoly_cons, prodPoly_cons] at h1; linarith)
  rcases hG.2 with ⟨K1, hK1, hK1bd⟩
  rcases polyGrowth_part2EBar (n' := n') hkn hlam j with ⟨heBar_c, C2, m2, hC2, hbd2⟩
  refine ⟨hG.1.sub (heBar_c.comp continuous_fst), K1 * C1 + C2, max m1 m2, by positivity,
    fun θ x₀ z₀ => ?_⟩
  set M := max m1 m2
  have h1 : |xzE n' p (fun X' z' =>
        baseLearner I0 lam (Fin.cons x₀ X') (responseVec (Fin.cons x₀ X') θ (Fin.cons z₀ z')) j -
          θ j)|
      ≤ K1 * C1 * prodPoly M θ * prodPoly M x₀ * (1 + |z₀|) ^ M := by
    have ha := hK1bd (θ, x₀, z₀); dsimp only at ha
    have hth := prodPoly_mono (le_max_left m1 m2) θ
    have hx := prodPoly_mono (le_max_left m1 m2) x₀
    have hz : (1 + |z₀|) ^ m1 ≤ (1 + |z₀|) ^ M :=
      pow_le_pow_right₀ (by linarith [abs_nonneg z₀]) (le_max_left m1 m2)
    have hm12 := mul_le_mul hth hx (prodPoly_nonneg m1 x₀) (prodPoly_nonneg M θ)
    have hm123 := mul_le_mul hm12 hz (by
      positivity) (mul_nonneg (prodPoly_nonneg M θ) (prodPoly_nonneg M x₀))
    have hm := mul_le_mul_of_nonneg_left hm123 (mul_nonneg hK1 hC1)
    linarith
  have h2 : |part2EBar n' p k lam θ j| ≤ C2 * prodPoly M θ * prodPoly M x₀ * (1 + |z₀|) ^ M := by
    have ha := hbd2 θ
    have hth := prodPoly_mono (le_max_right m1 m2) θ
    have hx1 : 1 ≤ prodPoly M x₀ := one_le_prodPoly M x₀
    have hz1 : 1 ≤ (1 + |z₀|) ^ M := one_le_pow₀ (by linarith [abs_nonneg z₀])
    have hxz : 1 ≤ prodPoly M x₀ * (1 + |z₀|) ^ M := by nlinarith
    have hprod : prodPoly m2 θ ≤ prodPoly M θ * prodPoly M x₀ * (1 + |z₀|) ^ M := by
      have := mul_le_mul hth hxz zero_le_one (prodPoly_nonneg M θ)
      linarith
    have hm := mul_le_mul_of_nonneg_left hprod hC2
    linarith
  unfold part2V1
  exact le_trans (abs_sub _ _) (by linarith)

lemma rnPolyGrowth_part2V1_sq {n' p k : ℕ} (hkn : k ≤ n' + 1) {lam : ℝ} (hlam : 0 < lam)
    (θ : Fin p → ℝ) (j : Fin p) :
    RNPolyGrowth p (fun x₀ z₀ => (part2V1 n' p k lam x₀ z₀ θ j) ^ 2) := by
  rcases polyGrowth_part2V1_joint (n' := n') hkn hlam j with ⟨hc, C, m, hC, hbd⟩
  have harg : Continuous (fun q : (Fin p → ℝ) × ℝ => (θ, q.1, q.2)) :=
    continuous_const.prodMk (continuous_fst.prodMk continuous_snd)
  have h1 : RNPolyGrowth p (fun x₀ z₀ => part2V1 n' p k lam x₀ z₀ θ j) :=
    ⟨(hc.comp harg).congr (fun _ => rfl),
      C * prodPoly m θ, m, mul_nonneg hC (prodPoly_nonneg m θ), fun x₀ z₀ =>
        (by have := hbd θ x₀ z₀; linarith)⟩
  have heq : (fun x₀ z₀ => (part2V1 n' p k lam x₀ z₀ θ j) ^ 2)
      = fun x₀ z₀ => part2V1 n' p k lam x₀ z₀ θ j * part2V1 n' p k lam x₀ z₀ θ j := by
    ext x₀ z₀; ring
  rw [heq]; exact rnPolyGrowth_mul h1 h1

lemma polyGrowth_rnE_sqNorm_part2V1 {n' p k : ℕ} (hkn : k ≤ n' + 1) {lam : ℝ} (hlam : 0 < lam) :
    PolyGrowth p (fun θ => rnE p (fun x₀ z₀ => sqNorm (part2V1 n' p k lam x₀ z₀ θ))) := by
  have hcoord : ∀ j : Fin p,
    PolyGrowth p (fun θ => rnE p (fun x₀ z₀ => (part2V1 n' p k lam x₀ z₀ θ j) ^ 2)) := by
    intro j
    rcases polyGrowth_part2V1_joint (n' := n') hkn hlam j with ⟨hc, C, m, hC, hbd⟩
    have hG := continuous_rnE_param (p := p)
      (F := fun q : (Fin p → ℝ) × (Fin p → ℝ) × ℝ => (part2V1 n' p k lam q.2.1 q.2.2 q.1 j) ^ 2)
      (B := fun θ => (C * prodPoly m θ) ^ 2) (m := 2 * m)
      (hc.pow 2) ((continuous_const.mul (continuous_prodPoly m)).pow 2) (fun _ => sq_nonneg _)
      fun θ x₀ z₀ => by
        dsimp only
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        have h1 := pow_le_pow_left₀ (abs_nonneg _) (hbd θ x₀ z₀) 2
        have hpx : (prodPoly m x₀) ^ 2 = prodPoly (2 * m) x₀ := by rw [sq, two_mul, prodPoly_add]
        have hpz : ((1 + |z₀|) ^ m) ^ 2 = (1 + |z₀|) ^ (2 * m) := by rw [← pow_mul, mul_comm]
        have hrew : (C * prodPoly m θ * prodPoly m x₀ * (1 + |z₀|) ^ m) ^ 2
            = (C * prodPoly m θ) ^ 2 * prodPoly (2 * m) x₀ * (1 + |z₀|) ^ (2 * m) := by
          rw [← hpx, ← hpz]; ring
        linarith
    rcases hG.2 with ⟨K, hK, hKbd⟩
    refine ⟨hG.1, K * C ^ 2, 2 * m, by positivity, fun θ => ?_⟩
    have h1 := hKbd θ; dsimp only at h1 ⊢
    have hpt : (prodPoly m θ) ^ 2 = prodPoly (2 * m) θ := by rw [sq, two_mul, prodPoly_add]
    have hrew : K * (C * prodPoly m θ) ^ 2 = K * C ^ 2 * prodPoly (2 * m) θ := by rw [← hpt]; ring
    linarith
  have heq : (fun θ => rnE p (fun x₀ z₀ => sqNorm (part2V1 n' p k lam x₀ z₀ θ)))
      = fun θ => ∑ j : Fin p, rnE p (fun x₀ z₀ => (part2V1 n' p k lam x₀ z₀ θ j) ^ 2) := by
    ext θ; exact rnE_finset_sum Finset.univ _ fun j _ => rnPolyGrowth_part2V1_sq hkn hlam θ j
  rw [heq]
  exact polyGrowth_finset_sum Finset.univ _ fun j _ => hcoord j

/-- Hajek lower bound: `expectedRisk (n' + 1) p lam k ≥ (k² / ((n'+1)*p)) * E[‖V₁‖²]`. -/
lemma expectedRisk_ge_hajek_part2V1 {n' p k : ℕ} (hp : 1 ≤ p) (hk1 : 1 ≤ k) (hkn : k ≤ n' + 1)
    {lam : ℝ} (hlam : 0 < lam) :
    ((k : ℝ) ^ 2 / (((n' + 1 : ℕ) : ℝ) * (p : ℝ)))
      * signalE p (fun θ => rnE p (fun x₀ z₀ => sqNorm (part2V1 n' p k lam x₀ z₀ θ)))
      ≤ expectedRisk (n' + 1) p lam k := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos_r : (0 : ℝ) < ((n' + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpg_sqNorm :
    DataPolyGrowth (n' + 1) p (fun X θ z =>
    sqNorm (fullEnsemble lam k X (responseVec X θ z) - θ)) :=
    dataPolyGrowth_finset_sum Finset.univ _ fun j _ =>
      dataPolyGrowth_pow (dataPolyGrowth_fullErr_coord hlam k hkn j) 2
  have hpt_θ : ∀ θ : Fin p → ℝ,
      ((k : ℝ) ^ 2 / ((n' + 1 : ℕ) : ℝ)) * rnE p (fun x₀ z₀ => sqNorm (part2V1 n' p k lam x₀ z₀ θ))
        ≤ xzE (n' + 1) p (fun X z => sqNorm (fullEnsemble lam k X (responseVec X θ z) - θ)) := by
    intro θ
    have hcoord_le : ∀ j : Fin p,
        ((k : ℝ) ^ 2 / ((n' + 1 : ℕ) : ℝ)) * rnE p (fun x₀ z₀ => (part2V1 n' p k lam x₀ z₀ θ j) ^ 2)
          ≤ xzE (n' + 1) p (fun X z => (fullEnsemble lam k X (responseVec X θ z) j - θ j) ^ 2) := by
      intro j
      have hF_pg :=
        xzPolyGrowth_of_dataPolyGrowth (dataPolyGrowth_fullErr_coord (n := n' + 1) hlam k hkn j) θ
      have hF_symm :
        ∀ (σ : Equiv.Perm (Fin (n' + 1))) (X : Fin (n' + 1) → Fin p → ℝ) (z : Fin (n' + 1) → ℝ),
          fullEnsemble lam k (X ∘ σ) (responseVec (X ∘ σ) θ (z ∘ σ)) j - θ j
            = fullEnsemble lam k X (responseVec X θ z) j - θ j := by
        intro σ X z
        have hresp : responseVec (X ∘ σ) θ (z ∘ σ) = (responseVec X θ z) ∘ σ := by ext l; rfl
        rw [hresp, fullEnsemble_comp_perm hlam k σ X (responseVec X θ z)]
      have hhaj := xzE_hajek_lower_bound hF_pg hF_symm
      have hW2 : (fun x₀ z₀ => (part2W1 n' p k lam x₀ z₀ θ j) ^ 2)
          = fun x₀ z₀ => ((k : ℝ) / ((n' + 1 : ℕ) : ℝ)) ^ 2 * (part2V1 n' p k lam x₀ z₀ θ j) ^ 2 :=
            by
        ext x₀ z₀; rw [part2W1_eq_ratio_mul_part2V1 hk1 hkn hlam x₀ z₀ θ j, mul_pow]
      change ((n' + 1 : ℕ) : ℝ) * rnE p (fun x₀ z₀ => (part2W1 n' p k lam x₀ z₀ θ j) ^ 2)
        ≤ xzE (n' + 1) p (fun X z => (fullEnsemble lam k X (responseVec X θ z) j - θ j) ^ 2) at hhaj
      rw [hW2, rnE_const_mul _ (rnPolyGrowth_part2V1_sq hkn hlam θ j)] at hhaj
      have hcoeff : ((n' + 1 : ℕ) : ℝ) * (((k : ℝ) / ((n' + 1 : ℕ) : ℝ)) ^ 2
            * rnE p (fun x₀ z₀ => (part2V1 n' p k lam x₀ z₀ θ j) ^ 2))
          = ((k : ℝ) ^ 2 / ((n' + 1 : ℕ) : ℝ)) *
            rnE p (fun x₀ z₀ => (part2V1 n' p k lam x₀ z₀ θ j) ^ 2) := by
        field_simp [hn_pos_r.ne']
      linarith
    have hsum_le := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hcoord_le j
    rw [← Finset.mul_sum,
      ← rnE_finset_sum Finset.univ _ (fun j _ => rnPolyGrowth_part2V1_sq hkn hlam θ j),
      ← xzE_finset_sum Finset.univ _ (fun j _ => by
        have h1 :=
          xzPolyGrowth_of_dataPolyGrowth (dataPolyGrowth_fullErr_coord (n := n' + 1) hlam k hkn j) θ
        have heq : (fun (X : Fin (n' + 1) → Fin p → ℝ) (z : Fin (n' + 1) → ℝ) =>
              (fullEnsemble lam k X (responseVec X θ z) j - θ j) ^ 2)
            = fun X z => (fullEnsemble lam k X (responseVec X θ z) j - θ j)
              * (fullEnsemble lam k X (responseVec X θ z) j - θ j) := by ext X z; ring
        rw [heq]; exact xzPolyGrowth_mul h1 h1)] at hsum_le
    exact hsum_le
  have hpg_xz_sqNorm :
    PolyGrowth p (fun θ =>
    xzE (n' + 1) p (fun X z => sqNorm (fullEnsemble lam k X (responseVec X θ z) - θ))) := by
    rcases hpg_sqNorm with ⟨hc, C, m, hC, hbd⟩
    have harg : Continuous (fun q : (Fin p → ℝ) × (Fin (n' + 1) → Fin p → ℝ) × (Fin (n' + 1) → ℝ) =>
        (q.2.1, q.1, q.2.2)) :=
      (continuous_fst.comp continuous_snd).prodMk
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
    have hG := continuous_xzE_param (n := n' + 1) (p := p)
      (F := fun q : (Fin p → ℝ) × (Fin (n' + 1) → Fin p → ℝ) × (Fin (n' + 1) → ℝ) =>
        sqNorm (fullEnsemble lam k q.2.1 (responseVec q.2.1 q.1 q.2.2) - q.1))
      (B := fun θ => C * prodPoly m θ) (m := m)
      ((hc.comp harg).congr fun _ => rfl)
      (continuous_const.mul (continuous_prodPoly m))
      (fun θ => mul_nonneg hC (prodPoly_nonneg m θ))
      (fun θ X z => by have h1 := hbd X θ z; dsimp only at h1 ⊢; linarith)
    rcases hG.2 with ⟨K, hK, hKbd⟩
    refine ⟨hG.1, K * C, m, mul_nonneg hK hC, fun θ => ?_⟩
    have h1 := hKbd θ; dsimp only at h1 ⊢; linarith
  have hpg_V1 := polyGrowth_rnE_sqNorm_part2V1 (n' := n') (p := p) hkn hlam
  have hsig_mono : signalE p (fun θ => ((k : ℝ) ^ 2 / ((n' + 1 : ℕ) : ℝ))
        * rnE p (fun x₀ z₀ => sqNorm (part2V1 n' p k lam x₀ z₀ θ)))
      ≤ signalE p (fun θ =>
        xzE (n' + 1) p (fun X z => sqNorm (fullEnsemble lam k X (responseVec X θ z) - θ))) :=
    signalE_mono (polyGrowth_const_mul _ hpg_V1) hpg_xz_sqNorm hpt_θ
  rw [signalE_const_mul _ hpg_V1] at hsig_mono
  have hrisk_eq : expectedRisk (n' + 1) p lam k
      = (p : ℝ)⁻¹ *
        signalE p (fun θ =>
        xzE (n' + 1) p (fun X z => sqNorm (fullEnsemble lam k X (responseVec X θ z) - θ))) := by
    unfold expectedRisk
    rw [dataE_const_mul (p : ℝ)⁻¹ hpg_sqNorm, dataE_swap_X_theta hpg_sqNorm]
    rfl
  rw [hrisk_eq]
  have hmul := mul_le_mul_of_nonneg_left hsig_mono (inv_nonneg.mpr (le_of_lt hp_pos))
  have hcoeff : (p : ℝ)⁻¹ * (((k : ℝ) ^ 2 / ((n' + 1 : ℕ) : ℝ))
        * signalE p (fun θ => rnE p (fun x₀ z₀ => sqNorm (part2V1 n' p k lam x₀ z₀ θ))))
      = ((k : ℝ) ^ 2 / (((n' + 1 : ℕ) : ℝ) * (p : ℝ)))
        * signalE p (fun θ => rnE p (fun x₀ z₀ => sqNorm (part2V1 n' p k lam x₀ z₀ θ))) := by ring
  linarith


end SolveAll.SubaggingOptimalSubsampleSize
end

end

end Papers.subagging_optimal_k
