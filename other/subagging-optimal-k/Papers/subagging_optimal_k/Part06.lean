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

public import Papers.subagging_optimal_k.Part05

/-!
# Underparameterized Optimal Subsample Sizes in Infinite-Ensemble M-Estimator Subagging (Part 6)

Part 6 of 14 of the Lean 4 formalization of Hexagon `2612.01042v1`.
-/

namespace Papers.subagging_optimal_k

@[expose] public section

noncomputable section
open Filter Topology BigOperators Matrix
namespace SolveAll.SubaggingOptimalSubsampleSize

/-- Row-permutation invariance of `designE n p`. -/
lemma designE_swap_zero_one {n p : ℕ} {f : (Fin (n + 2) → Fin p → ℝ) → ℝ}
    (hf : MatPolyGrowth (n + 2) p f) :
    designE (n + 2) p (fun X => f (X ∘ Equiv.swap (0 : Fin (n + 2)) (1 : Fin (n + 2))))
      = designE (n + 2) p f := by
  rcases hf with ⟨hfc, C, m, hC, hbd⟩
  have hcons : Continuous (fun q : ((Fin p → ℝ) × (Fin p → ℝ)) × (Fin n → Fin p → ℝ) =>
      Fin.cons (α := fun _ => Fin p → ℝ) q.1.1 (Fin.cons (α := fun _ => Fin p → ℝ) q.1.2 q.2)) :=
    continuous_fin_cons (f := fun q : ((Fin p → ℝ) × (Fin p → ℝ)) × (Fin n → Fin p → ℝ) => q.1.1)
      (g := fun q => Fin.cons (α := fun _ => Fin p → ℝ) q.1.2 q.2)
      (continuous_fst.comp continuous_fst)
      (continuous_fin_cons (f := fun q : ((Fin p → ℝ) × (Fin p → ℝ)) × (Fin n → Fin p → ℝ) => q.1.2)
        (g := fun q => q.2) (continuous_snd.comp continuous_fst) continuous_snd)
  have hG := continuous_designE_param (p := p) (n := n)
    (F := fun q : ((Fin p → ℝ) × (Fin p → ℝ)) × (Fin n → Fin p → ℝ) =>
      f (Fin.cons q.1.1 (Fin.cons q.1.2 q.2)))
    (B := fun q : (Fin p → ℝ) × (Fin p → ℝ) => C * prodPoly m q.1 * prodPoly m q.2) (m := m)
    (hfc.comp hcons)
    ((continuous_const.mul ((continuous_prodPoly m).comp continuous_fst)).mul
      ((continuous_prodPoly m).comp continuous_snd))
    (fun q => mul_nonneg (mul_nonneg hC (prodPoly_nonneg m q.1)) (prodPoly_nonneg m q.2))
    fun q X => by
      have := hbd (Fin.cons q.1 (Fin.cons q.2 X))
      rw [matProdPoly_cons, matProdPoly_cons] at this; linarith
  have hM1_nn : 0 ≤ g1E (fun t => (1 + |t|) ^ m) :=
    g1E_nonneg (polyGrowth1_pow (polyGrowth1_add (polyGrowth1_const 1) polyGrowth1_abs) m)
      (fun _ => by positivity)
  have hK_nn : 0 ≤ ((g1E (fun t => (1 + |t|) ^ m) * (1 + |(Real.sqrt (p : ℝ))⁻¹|) ^ m) ^ p) ^ n :=
    pow_nonneg (pow_nonneg (mul_nonneg hM1_nn (by positivity)) p) n
  have hswap01 : ∀ (x₀ x₁ : Fin p → ℝ) (X : Fin n → Fin p → ℝ),
      (Fin.cons x₀ (Fin.cons x₁ X)) ∘ Equiv.swap (0 : Fin (n + 2)) (1 : Fin (n + 2))
        = Fin.cons x₁ (Fin.cons x₀ X) := by
    intro x₀ x₁ X; ext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · simp [Equiv.swap_apply_left]
    · simp [Equiv.swap_apply_right]
    · have hne0 : k.succ.succ ≠ (0 : Fin (n + 2)) := Fin.succ_ne_zero _
      have hne1 : k.succ.succ ≠ (1 : Fin (n + 2)) := by
        intro h; have := congrArg Fin.val h; simp at this
      simp [Function.comp, Equiv.swap_apply_of_ne_of_ne hne0 hne1]
  change gaussRowE p (fun x₀ => gaussRowE p (fun x₁ => designE n p (fun X =>
      f ((Fin.cons x₀ (Fin.cons x₁ X)) ∘ Equiv.swap (0 : Fin (n + 2)) (1 : Fin (n + 2))))))
    = gaussRowE p (fun x₀ =>
      gaussRowE p (fun x₁ => designE n p (fun X => f (Fin.cons x₀ (Fin.cons x₁ X)))))
  have hrew : (fun x₀ => gaussRowE p (fun x₁ => designE n p (fun X =>
        f ((Fin.cons x₀ (Fin.cons x₁ X)) ∘ Equiv.swap (0 : Fin (n + 2)) (1 : Fin (n + 2))))))
      = (fun x₀ =>
        gaussRowE p (fun x₁ => designE n p (fun X => f (Fin.cons x₁ (Fin.cons x₀ X))))) := by
    ext x₀; congr 1; ext x₁; congr 1; ext X; rw [hswap01]
  rw [hrew]
  exact (gaussRowE_swap_gaussRowE hG.1 (mul_nonneg hK_nn hC)
    fun x y => by have := hG.2 (x, y); linarith).symm

lemma matPolyGrowth_comp_perm {n p : ℕ} (σ : Equiv.Perm (Fin n)) {f : (Fin n → Fin p → ℝ) → ℝ}
    (hf : MatPolyGrowth n p f) : MatPolyGrowth n p (fun X => f (X ∘ σ)) := by
  rcases hf with ⟨hfc, C, m, hC, hbd⟩
  refine ⟨hfc.comp (continuous_pi fun i => continuous_apply (σ i)), C, m, hC, fun X => ?_⟩
  simpa [matProdPoly_perm] using hbd (X ∘ σ)

lemma designE_swap_fin {p : ℕ} :
    ∀ {n : ℕ} (i j : Fin n) {f : (Fin n → Fin p → ℝ) → ℝ}, MatPolyGrowth n p f →
      designE n p (fun X => f (X ∘ Equiv.swap i j)) = designE n p f
  | 0, i, _, _, _ => Fin.elim0 i
  | 1, i, j, _, _ => by
    have hij : i = j := Subsingleton.elim i j
    subst hij; simp
  | n + 2, i, j, f, hf => by
    have hsucc : ∀ (i' j' : Fin (n + 1)) {g : (Fin (n + 2) → Fin p → ℝ) → ℝ},
      MatPolyGrowth (n + 2) p g →
        designE (n + 2) p (fun X => g (X ∘ Equiv.swap i'.succ j'.succ)) = designE (n + 2) p g := by
      intro i' j' g hg
      change gaussRowE p (fun x₀ =>
        designE (n + 1) p (fun X => g ((Fin.cons x₀ X) ∘ Equiv.swap i'.succ j'.succ)))
        = gaussRowE p (fun x₀ => designE (n + 1) p (fun X => g (Fin.cons x₀ X)))
      congr 1; ext x₀
      have hrew :
        (fun X : Fin (n + 1) → Fin p → ℝ => g ((Fin.cons x₀ X) ∘ Equiv.swap i'.succ j'.succ))
          = (fun X => g (Fin.cons x₀ (X ∘ Equiv.swap i' j'))) := by
        ext X; rw [cons_comp_swap_succ]
      rw [hrew]
      exact designE_swap_fin i' j' (matPolyGrowth_cons_slice hg x₀)
    have hzero : ∀ (j' : Fin (n + 1)),
        designE (n + 2) p (fun X => f (X ∘ Equiv.swap (0 : Fin (n + 2)) j'.succ)) =
          designE (n + 2) p f := by
      intro j'
      refine Fin.cases ?_ (fun j'' => ?_) j'
      · exact designE_swap_zero_one hf
      · have hconj := swap_zero_succ_succ_conj j''
        have hcomp : ∀ X : Fin (n + 2) → Fin p → ℝ,
            X ∘ Equiv.swap (0 : Fin (n + 2)) j''.succ.succ
              = ((X ∘ Equiv.swap (0 : Fin (n + 2)) 1)
                ∘ Equiv.swap (1 : Fin (n + 2)) j''.succ.succ)
                ∘ Equiv.swap (0 : Fin (n + 2)) 1 := by
          intro X; ext k; rw [hconj]; rfl
        have hrew0 : (fun X => f (X ∘ Equiv.swap (0 : Fin (n + 2)) j''.succ.succ))
            = (fun X => f (((X ∘ Equiv.swap (0 : Fin (n + 2)) 1)
                ∘ Equiv.swap (1 : Fin (n + 2)) j''.succ.succ)
                ∘ Equiv.swap (0 : Fin (n + 2)) 1)) := by
          ext X; rw [hcomp]
        rw [hrew0]
        have hg1 := matPolyGrowth_comp_perm (Equiv.swap (0 : Fin (n + 2)) 1) hf
        have hg2 := matPolyGrowth_comp_perm (Equiv.swap (1 : Fin (n + 2)) j''.succ.succ) hg1
        have hA := designE_swap_zero_one hg2
        have hB := hsucc (0 : Fin (n + 1)) j''.succ hg1
        have hC := designE_swap_zero_one hf
        simpa only [Function.comp] using hA.trans (hB.trans hC)
    refine Fin.cases ?_ (fun i' => ?_) i
    · refine Fin.cases ?_ (fun j' => ?_) j
      · simp
      · exact hzero j'
    · refine Fin.cases ?_ (fun j' => ?_) j
      · rw [Equiv.swap_comm]; exact hzero i'
      · exact hsucc i' j' hf

lemma designE_perm {n p : ℕ} (σ : Equiv.Perm (Fin n)) {f : (Fin n → Fin p → ℝ) → ℝ}
    (hf : MatPolyGrowth n p f) : designE n p (fun X => f (X ∘ σ)) = designE n p f := by
  induction σ using Equiv.Perm.swap_induction_on generalizing f with
  | one => simp
  | swap_mul τ a b _ ih =>
    have hcomp : (fun X : Fin n → Fin p → ℝ => f (X ∘ ⇑(Equiv.swap a b * τ)))
        = (fun X => f ((X ∘ ⇑(Equiv.swap a b)) ∘ ⇑τ)) := by ext X; congr 1
    rw [hcomp, designE_swap_fin a b (matPolyGrowth_comp_perm τ hf)]
    exact ih hf

/-! ### Section 3b-ii: 2D Givens Invariance, Orthogonal Invariance, Givens QR, and Laplace Bound -/

/-- Super-polynomial decay for general Gaussian rate `exp(-α * x^2)` (`α > 0`). -/
lemma exists_tail_exp_neg_alpha_sq {α : ℝ} (hα : 0 < α) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, (1 + |x|) ^ m * expR (-(α * x ^ 2)) ≤ C / (1 + x ^ 2) := by
  obtain ⟨Cw, hCw, hbw⟩ := exists_tail_mul_gaussWeight m
  let s : ℝ := Real.sqrt (2 * α)
  have hs : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = 2 * α := Real.sq_sqrt (by linarith)
  let C : ℝ := (1 + s⁻¹) ^ m * Cw * (1 + s⁻¹ ^ 2)
  refine ⟨C, by positivity, fun x => ?_⟩
  let y : ℝ := s * x
  have hx_eq : x = s⁻¹ * y := by dsimp [y]; field_simp [hs.ne']
  have hexp : expR (-(α * x ^ 2)) = gaussWeight y := by
    unfold gaussWeight
    congr 1
    dsimp [y]
    rw [mul_pow, hs_sq]; ring
  have h1x : 1 + |x| ≤ (1 + s⁻¹) * (1 + |y|) := by
    rw [hx_eq, abs_mul, abs_of_pos (inv_pos.mpr hs)]
    nlinarith [inv_pos.mpr hs, abs_nonneg y]
  have hpow : (1 + |x|) ^ m ≤ (1 + s⁻¹) ^ m * (1 + |y|) ^ m := by
    calc
      (1 + |x|) ^ m ≤ ((1 + s⁻¹) * (1 + |y|)) ^ m :=
        pow_le_pow_left₀ (by linarith [abs_nonneg x]) h1x m
      _ = (1 + s⁻¹) ^ m * (1 + |y|) ^ m := mul_pow _ _ m
  have h1x2 : 1 + x ^ 2 ≤ (1 + s⁻¹ ^ 2) * (1 + y ^ 2) := by
    rw [hx_eq, mul_pow]
    nlinarith [sq_nonneg s⁻¹, sq_nonneg y]
  have hinv_le : 1 / (1 + y ^ 2) ≤ (1 + s⁻¹ ^ 2) / (1 + x ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  calc
    (1 + |x|) ^ m * expR (-(α * x ^ 2))
        = (1 + |x|) ^ m * gaussWeight y := by rw [hexp]
    _ ≤ ((1 + s⁻¹) ^ m * (1 + |y|) ^ m) * gaussWeight y :=
          mul_le_mul_of_nonneg_right hpow (le_of_lt (gaussWeight_pos y))
    _ = (1 + s⁻¹) ^ m * ((1 + |y|) ^ m * gaussWeight y) := by ring
    _ ≤ (1 + s⁻¹) ^ m * (Cw / (1 + y ^ 2)) :=
          mul_le_mul_of_nonneg_left (hbw y) (by positivity)
    _ = (1 + s⁻¹) ^ m * Cw * (1 / (1 + y ^ 2)) := by ring
    _ ≤ (1 + s⁻¹) ^ m * Cw * ((1 + s⁻¹ ^ 2) / (1 + x ^ 2)) :=
          mul_le_mul_of_nonneg_left hinv_le (by positivity)
    _ = C / (1 + x ^ 2) := by dsimp [C]; ring

/-- Nonzero scaling change of variable for `HasImpInt`: `|c| * ∫ f(c x) dx = ∫ f(u) du`. -/
lemma hasImpInt_scale_nonzero {f : ℝ → ℝ} {I c : ℝ} (hc : c ≠ 0) (hf : HasImpInt f I) :
    HasImpInt (fun x => |c| * f (c * x)) I := by
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · have hpos : 0 < -c := by linarith
    have h1 := hasImpInt_neg_arg (hasImpInt_mul_const hpos hf)
    have heq : (fun x => -c * f (-c * -x)) = (fun x => |c| * f (c * x)) := by
      ext x; rw [abs_of_neg hc_neg]; congr 2; ring
    rwa [heq] at h1
  · have h1 := hasImpInt_mul_const hc_pos hf
    have heq : (fun x => c * f (c * x)) = (fun x => |c| * f (c * x)) := by
      ext x; rw [abs_of_pos hc_pos]
    rwa [heq] at h1

lemma impInt_scale_nonzero {f : ℝ → ℝ} {c : ℝ} (hc : c ≠ 0) (hf : ImpIntegrable f) :
    impInt (fun x => f (c * x)) = |c|⁻¹ * impInt f := by
  have h1 := hasImpInt_scale_nonzero hc (hasImpInt_impInt hf)
  have h2 := hasImpInt_const_mul |c|⁻¹ h1
  have habs_ne : |c| ≠ 0 := abs_ne_zero.mpr hc
  have heq : (fun x => |c|⁻¹ * (|c| * f (c * x))) = (fun x => f (c * x)) := by
    ext x; field_simp [habs_ne]
  rw [heq] at h2
  exact impInt_eq_of_hasImpInt h2

/-- Express `g1E (fun x => g1E (fun y => H (x, y)))` as a double improper integral. -/
lemma g1E_g1E_eq_impInt {H : ℝ × ℝ → ℝ} {C : ℝ} {m : ℕ} (hH : Continuous H) (hC : 0 ≤ C)
    (hbd : ∀ x y, |H (x, y)| ≤ C * (1 + |x|) ^ m * (1 + |y|) ^ m) :
    g1E (fun x => g1E (fun y => H (x, y)))
      = gaussNorm⁻¹ * gaussNorm⁻¹ *
          impInt (fun x => impInt (fun y => H (x, y) * gaussWeight x * gaussWeight y)) := by
  obtain ⟨Cw, hCw, hbw⟩ := exists_tail_mul_gaussWeight m
  have hK_cont : Continuous (fun p : ℝ × ℝ => H p * gaussWeight p.1 * gaussWeight p.2) :=
    (hH.mul (continuous_gaussWeight.comp continuous_fst)).mul
      (continuous_gaussWeight.comp continuous_snd)
  have hK_bd : ∀ x y, |H (x, y) * gaussWeight x * gaussWeight y|
      ≤ (C * Cw * Cw) / ((1 + x ^ 2) * (1 + y ^ 2)) := by
    intro x y
    rw [abs_mul, abs_mul, abs_of_pos (gaussWeight_pos x), abs_of_pos (gaussWeight_pos y)]
    have h1 : |H (x, y)| * gaussWeight x * gaussWeight y
        ≤ C * ((1 + |x|) ^ m * gaussWeight x) * ((1 + |y|) ^ m * gaussWeight y) := by
      have := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hbd x y) (le_of_lt (gaussWeight_pos x)))
        (le_of_lt (gaussWeight_pos y))
      linarith
    have h2 : ((1 + |x|) ^ m * gaussWeight x) * ((1 + |y|) ^ m * gaussWeight y)
        ≤ (Cw / (1 + x ^ 2)) * (Cw / (1 + y ^ 2)) :=
      mul_le_mul (hbw x) (hbw y)
        (mul_nonneg (by positivity) (le_of_lt (gaussWeight_pos y))) (by positivity)
    calc
      |H (x, y)| * gaussWeight x * gaussWeight y
          ≤ C * (((1 + |x|) ^ m * gaussWeight x) * ((1 + |y|) ^ m * gaussWeight y)) := by linarith
      _ ≤ C * ((Cw / (1 + x ^ 2)) * (Cw / (1 + y ^ 2))) := mul_le_mul_of_nonneg_left h2 hC
      _ = (C * Cw * Cw) / ((1 + x ^ 2) * (1 + y ^ 2)) := by rw [div_mul_div_comm]; ring
  unfold g1E
  have hinner : ∀ x : ℝ, impInt (fun y => H (x, y) * gaussWeight y) * gaussWeight x
      = impInt (fun y => H (x, y) * gaussWeight x * gaussWeight y) := by
    intro x
    have hpg : PolyGrowth1 (fun y => H (x, y)) :=
      ⟨hH.comp (continuous_const.prodMk continuous_id), C * (1 + |x|) ^ m, m, by positivity,
        fun y => hbd x y⟩
    have h1 :=
      hasImpInt_const_mul (gaussWeight x) (hasImpInt_impInt (impIntegrable_mul_gaussWeight hpg))
    have heq : (fun y => gaussWeight x * (H (x, y) * gaussWeight y))
        = (fun y => H (x, y) * gaussWeight x * gaussWeight y) := by ext y; ring
    rw [heq] at h1
    rw [impInt_eq_of_hasImpInt h1]; ring
  have hinner2 : (fun x => gaussNorm⁻¹ * impInt (fun y => H (x, y) * gaussWeight y) * gaussWeight x)
      = (fun x => gaussNorm⁻¹ * impInt (fun y => H (x, y) * gaussWeight x * gaussWeight y)) := by
    ext x; rw [mul_assoc, hinner x]
  rw [hinner2]
  have hcont_x : Continuous (fun x => impInt (fun y => H (x, y) * gaussWeight x * gaussWeight y)) :=
    continuous_impInt_param_of_sep_tail (by positivity) hK_cont hK_bd
  have htail_x : ∀ x, |impInt (fun y => H (x, y) * gaussWeight x * gaussWeight y)|
      ≤ (4 * (C * Cw * Cw)) / (1 + x ^ 2) := by
    intro x
    have hMx : 0 ≤ (C * Cw * Cw) / (1 + x ^ 2) := by positivity
    have hcy : Continuous (fun y => H (x, y) * gaussWeight x * gaussWeight y) :=
      hK_cont.comp (continuous_const.prodMk continuous_id)
    have hby : ∀ y,
      |H (x, y) * gaussWeight x * gaussWeight y| ≤ ((C * Cw * Cw) / (1 + x ^ 2)) / (1 + y ^ 2) :=
      fun y => by rw [div_div]; exact hK_bd x y
    have hinv_cont : Continuous (fun y : ℝ => 1 / (1 + y ^ 2)) :=
      continuous_const.div (continuous_const.add (continuous_id.pow 2)) (fun _ => by positivity)
    have hinv_imp := hasImpInt_impInt (impIntegrable_of_tail_inv_sq (M := 1) zero_le_one hinv_cont
      (fun y => by rw [abs_of_pos (by positivity)]))
    have h1 := hasImpInt_impInt (impIntegrable_of_tail_inv_sq hMx hcy hby)
    have h2 := hasImpInt_const_mul ((C * Cw * Cw) / (1 + x ^ 2)) hinv_imp
    have hp := hasImpInt_mono h1 h2 fun y => by
      have := (abs_le.mp (hby y)).2
      have : ((C * Cw * Cw) / (1 + x ^ 2)) / (1 + y ^ 2) =
        ((C * Cw * Cw) / (1 + x ^ 2)) * (1 / (1 + y ^ 2)) := by ring
      linarith
    have hn := hasImpInt_mono (hasImpInt_const_mul (-1) h1) h2 fun y => by
      have := (abs_le.mp (hby y)).1
      have : ((C * Cw * Cw) / (1 + x ^ 2)) / (1 + y ^ 2) =
        ((C * Cw * Cw) / (1 + x ^ 2)) * (1 / (1 + y ^ 2)) := by ring
      simp only [neg_one_mul]; linarith
    have habs : |impInt (fun y => H (x, y) * gaussWeight x * gaussWeight y)|
        ≤ ((C * Cw * Cw) / (1 + x ^ 2)) * impInt (fun y => 1 / (1 + y ^ 2)) :=
      abs_le.mpr ⟨by linarith, hp⟩
    calc
      |impInt (fun y => H (x, y) * gaussWeight x * gaussWeight y)|
          ≤ ((C * Cw * Cw) / (1 + x ^ 2)) * 4 :=
            le_trans habs (mul_le_mul_of_nonneg_left impInt_inv_one_add_sq_le hMx)
      _ = (4 * (C * Cw * Cw)) / (1 + x ^ 2) := by ring
  have himp_x := hasImpInt_impInt (impIntegrable_of_tail_inv_sq (by positivity) hcont_x htail_x)
  rw [impInt_eq_of_hasImpInt (hasImpInt_const_mul gaussNorm⁻¹ himp_x)]; ring

/-- Exact 2D Gaussian weight invariance under rotation: `gaussWeight (cx - sy) * gaussWeight (sx +
cy) = gaussWeight x * gaussWeight y`. -/
lemma gaussWeight_rot {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (x y : ℝ) :
    gaussWeight (c * x - s * y) * gaussWeight (s * x + c * y) = gaussWeight x * gaussWeight y := by
  unfold gaussWeight
  rw [← expR_add, ← expR_add]
  congr 1
  have hid : (c * x - s * y) ^ 2 + (s * x + c * y) ^ 2 = (c ^ 2 + s ^ 2) * (x ^ 2 + y ^ 2) := by
    ring
  rw [show -((c * x - s * y) ^ 2 / 2) + -((s * x + c * y) ^ 2 / 2)
      = -(((c * x - s * y) ^ 2 + (s * x + c * y) ^ 2) / 2) by ring, hid, hcs, one_mul]
  ring

/-- Helper: separable inverse-quadratic tail bound for `G (a1 * u + b1 * v, a2 * u + b2 * v)` when
    the linear map `(u, v) ↦ (a1*u + b1*v, a2*u + b2*v)` is lower-bounded by `α * (u^2 + v^2)`. -/
lemma sep_tail_linear_gauss {F : ℝ × ℝ → ℝ} {C : ℝ} {m : ℕ} (hC : 0 ≤ C)
    (hbd : ∀ u v, |F (u, v)| ≤ C * (1 + |u|) ^ m * (1 + |v|) ^ m)
    {a1 b1 a2 b2 α : ℝ} (hα : 0 < α)
    (hquad : ∀ u v, α * (u ^ 2 + v ^ 2) ≤ (a1 * u + b1 * v) ^ 2 + (a2 * u + b2 * v) ^ 2) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u v,
      |F (a1 * u + b1 * v, a2 * u + b2 * v)
        * gaussWeight (a1 * u + b1 * v) * gaussWeight (a2 * u + b2 * v)|
        ≤ M / ((1 + u ^ 2) * (1 + v ^ 2)) := by
  let L : ℝ := 1 + |a1| + |b1| + |a2| + |b2|
  have hL : 1 ≤ L := by
    dsimp [L]; linarith [abs_nonneg a1, abs_nonneg b1, abs_nonneg a2, abs_nonneg b2]
  obtain ⟨Ce, hCe, hbe⟩ := exists_tail_exp_neg_alpha_sq (α := α / 2) (by linarith) (2 * m)
  refine ⟨C * L ^ (2 * m) * Ce * Ce, by positivity, fun u v => ?_⟩
  set x1 := a1 * u + b1 * v
  set x2 := a2 * u + b2 * v
  have h1 : 1 + |x1| ≤ L * (1 + |u|) * (1 + |v|) := by
    have htri : |x1| ≤ |a1| * |u| + |b1| * |v| := by
      dsimp [x1]; rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    have hL1 : 1 + |a1| + |b1| ≤ L := by dsimp [L]; linarith [abs_nonneg a2, abs_nonneg b2]
    have hstep1 : 1 + |x1| ≤ (1 + |a1| + |b1|) * ((1 + |u|) * (1 + |v|)) := by
      have huv : 0 ≤ |u| * |v| := mul_nonneg (abs_nonneg u) (abs_nonneg v)
      have ha1 : 0 ≤ |a1| := abs_nonneg a1
      have hb1 : 0 ≤ |b1| := abs_nonneg b1
      nlinarith [abs_nonneg u, abs_nonneg v]
    have hstep2 := mul_le_mul_of_nonneg_right hL1
      (mul_nonneg (show 0 ≤ 1 + |u| by linarith [abs_nonneg u]) (show 0 ≤
        1 + |v| by linarith [abs_nonneg v]))
    linarith
  have h2 : 1 + |x2| ≤ L * (1 + |u|) * (1 + |v|) := by
    have htri : |x2| ≤ |a2| * |u| + |b2| * |v| := by
      dsimp [x2]; rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    have hL2 : 1 + |a2| + |b2| ≤ L := by dsimp [L]; linarith [abs_nonneg a1, abs_nonneg b1]
    have hstep1 : 1 + |x2| ≤ (1 + |a2| + |b2|) * ((1 + |u|) * (1 + |v|)) := by
      have huv : 0 ≤ |u| * |v| := mul_nonneg (abs_nonneg u) (abs_nonneg v)
      have ha2 : 0 ≤ |a2| := abs_nonneg a2
      have hb2 : 0 ≤ |b2| := abs_nonneg b2
      nlinarith [abs_nonneg u, abs_nonneg v]
    have hstep2 := mul_le_mul_of_nonneg_right hL2
      (mul_nonneg (show 0 ≤ 1 + |u| by linarith [abs_nonneg u]) (show 0 ≤
        1 + |v| by linarith [abs_nonneg v]))
    linarith
  have hp1 : (1 + |x1|) ^ m ≤ L ^ m * (1 + |u|) ^ m * (1 + |v|) ^ m := by
    calc
      (1 + |x1|) ^ m ≤ (L * (1 + |u|) * (1 + |v|)) ^ m :=
        pow_le_pow_left₀ (by linarith [abs_nonneg x1]) h1 m
      _ = L ^ m * (1 + |u|) ^ m * (1 + |v|) ^ m := by rw [mul_pow, mul_pow]
  have hp2 : (1 + |x2|) ^ m ≤ L ^ m * (1 + |u|) ^ m * (1 + |v|) ^ m := by
    calc
      (1 + |x2|) ^ m ≤ (L * (1 + |u|) * (1 + |v|)) ^ m :=
        pow_le_pow_left₀ (by linarith [abs_nonneg x2]) h2 m
      _ = L ^ m * (1 + |u|) ^ m * (1 + |v|) ^ m := by rw [mul_pow, mul_pow]
  have hF_le : |F (x1, x2)| ≤ C * L ^ (2 * m) * (1 + |u|) ^ (2 * m) * (1 + |v|) ^ (2 * m) := by
    have hmul := mul_le_mul hp1 hp2 (by positivity) (by positivity)
    have hpow2 : ∀ t : ℝ, t ^ m * t ^ m = t ^ (2 * m) := fun t => by rw [← pow_add, two_mul]
    calc
      |F (x1, x2)| ≤ C * (1 + |x1|) ^ m * (1 + |x2|) ^ m := hbd x1 x2
      _ = C * ((1 + |x1|) ^ m * (1 + |x2|) ^ m) := by ring
      _ ≤ C * ((L ^ m * (1 + |u|) ^ m * (1 + |v|) ^ m) * (L ^ m * (1 + |u|) ^ m * (1 + |v|) ^ m)) :=
            mul_le_mul_of_nonneg_left hmul hC
      _ = C * (L ^ m * L ^ m) * ((1 + |u|) ^ m * (1 + |u|) ^ m) *
        ((1 + |v|) ^ m * (1 + |v|) ^ m) := by ring
      _ = C * L ^ (2 * m) * (1 + |u|) ^ (2 * m) * (1 + |v|) ^ (2 * m) := by rw [hpow2, hpow2, hpow2]
  have hgw : gaussWeight x1 * gaussWeight x2 ≤ expR (-(α / 2 * u ^ 2)) * expR (-(α / 2 * v ^ 2)) :=
    by
    unfold gaussWeight
    rw [← expR_add, ← expR_add]
    refine monotone_expR ?_
    have := hquad u v
    dsimp [x1, x2]; linarith
  rw [abs_mul, abs_mul, abs_of_pos (gaussWeight_pos x1), abs_of_pos (gaussWeight_pos x2), mul_assoc]
  have hprod_le : |F (x1, x2)| * (gaussWeight x1 * gaussWeight x2)
      ≤ C * L ^ (2 * m) * (((1 + |u|) ^ (2 * m) * expR (-(α / 2 * u ^ 2)))
        * ((1 + |v|) ^ (2 * m) * expR (-(α / 2 * v ^ 2)))) := by
    have hmul :=
      mul_le_mul hF_le hgw
      (mul_nonneg (le_of_lt (gaussWeight_pos x1)) (le_of_lt (gaussWeight_pos x2)))
      (by positivity)
    linarith
  have htail : ((1 + |u|) ^ (2 * m) * expR (-(α / 2 * u ^ 2)))
      * ((1 + |v|) ^ (2 * m) * expR (-(α / 2 * v ^ 2)))
      ≤ (Ce / (1 + u ^ 2)) * (Ce / (1 + v ^ 2)) :=
    mul_le_mul (hbe u) (hbe v) (mul_nonneg (by positivity) (le_of_lt (expR_pos _))) (by positivity)
  calc
    |F (x1, x2)| * (gaussWeight x1 * gaussWeight x2)
        ≤ C * L ^ (2 * m) * ((Ce / (1 + u ^ 2)) * (Ce / (1 + v ^ 2))) :=
          le_trans hprod_le (mul_le_mul_of_nonneg_left htail (by positivity))
    _ = C * L ^ (2 * m) * Ce * Ce / ((1 + u ^ 2) * (1 + v ^ 2)) := by rw [div_mul_div_comm]; ring

/-- Helper for `g2E_givens`: 3-shear invariance of the double improper integral for `c ≠ 0`. -/
lemma impInt_rot_nonzero {c s : ℝ} (hc : c ≠ 0) (hcs : c ^ 2 + s ^ 2 = 1)
    {F : ℝ × ℝ → ℝ} {C : ℝ} {m : ℕ} (hF : Continuous F) (hC : 0 ≤ C)
    (hbd : ∀ u v, |F (u, v)| ≤ C * (1 + |u|) ^ m * (1 + |v|) ^ m) :
    impInt (fun x => impInt (fun y =>
      F (c * x - s * y, s * x + c * y) * gaussWeight (c * x - s * y) * gaussWeight (s * x + c * y)))
      = impInt (fun u => impInt (fun v => F (u, v) * gaussWeight u * gaussWeight v)) := by
  let G : ℝ × ℝ → ℝ := fun p => F p * gaussWeight p.1 * gaussWeight p.2
  have hG_cont : Continuous G :=
    (hF.mul (continuous_gaussWeight.comp continuous_fst)).mul
      (continuous_gaussWeight.comp continuous_snd)
  change impInt (fun x => impInt (fun y => G (c * x - s * y, s * x + c * y)))
    = impInt (fun u => impInt (fun v => G (u, v)))
  -- Step 1: swap (x, y)
  obtain ⟨M0, hM0, hbd0⟩ := sep_tail_linear_gauss hC hbd (a1 := c) (b1 := -s) (a2 := s) (b2 := c)
    (α := 1) zero_lt_one (fun x y => by
      have hid : (c * x + -s * y) ^ 2 + (s * x + c * y) ^ 2 = (c ^ 2 + s ^ 2) * (x ^ 2 + y ^ 2) :=
        by ring
      rw [hid, hcs])
  have hK0_cont : Continuous (fun p : ℝ × ℝ => G (c * p.1 - s * p.2, s * p.1 + c * p.2)) :=
    hG_cont.comp
      (((continuous_const.mul continuous_fst).sub (continuous_const.mul continuous_snd)).prodMk
      ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)))
  have hstep1 : impInt (fun x => impInt (fun y => G (c * x - s * y, s * x + c * y)))
      = impInt (fun y => impInt (fun x => G (c * x - s * y, s * x + c * y))) :=
    impInt_swap_of_sep_tail hM0 hK0_cont fun x y => by simpa [G, sub_eq_add_neg] using hbd0 x y
  -- Step 2: shear `x = u' + (s/c) * y` at fixed `y`
  let t : ℝ := s / c
  have hstep2 : ∀ y : ℝ, impInt (fun x => G (c * x - s * y, s * x + c * y))
      = impInt (fun u' => G (c * u', s * u' + c⁻¹ * y)) := by
    intro y
    have hshift := impInt_add_const_of_tail (f := fun x => G (c * x - s * y, s * x + c * y)) (t * y)
      (M := M0 / (1 + y ^ 2)) (by positivity)
      (hK0_cont.comp (continuous_id.prodMk continuous_const)) fun x => by
        have := hbd0 x y
        rw [div_div, mul_comm (1 + y ^ 2)]
        simpa [G, sub_eq_add_neg] using this
    rw [← hshift]
    congr 1; ext u'
    have h1 : c * (u' + t * y) - s * y = c * u' := by dsimp [t]; field_simp [hc]; ring
    have h2 : s * (u' + t * y) + c * y = s * u' + c⁻¹ * y := by
      dsimp [t]; field_simp [hc]
      have : s * (u' * c + s * y) + c ^ 2 * y = s * u' * c + (c ^ 2 + s ^ 2) * y := by ring
      rw [this, hcs]; ring
    rw [h1, h2]
  -- Step 3: swap `(y, u')` in `G (c * u', s * u' + c⁻¹ * y)`
  have hα1 : 0 < 1 / (2 * (1 + t ^ 2)) := by positivity
  obtain ⟨M1, hM1, hbd1⟩ := sep_tail_linear_gauss hC hbd
    (a1 := 0) (b1 := c) (a2 := c⁻¹) (b2 := s) (α := 1 / (2 * (1 + t ^ 2))) hα1 fun y u' => by
      have hid : (0 * y + c * u') ^ 2 + (c⁻¹ * y + s * u') ^ 2 = (u' + t * y) ^ 2 + y ^ 2 := by
        dsimp [t]
        field_simp [hc]
        have h1 : c ^ 2 * (0 * y + c * u') ^ 2 + (y + c * u' * s) ^ 2
            = (c ^ 2 + s ^ 2) * (c ^ 2 * u' ^ 2) + y ^ 2 + 2 * s * c * u' * y := by ring
        have h2 : (c * u' + y * s) ^ 2 + y ^ 2 * c ^ 2
            = c ^ 2 * u' ^ 2 + 2 * s * c * u' * y + (c ^ 2 + s ^ 2) * y ^ 2 := by ring
        rw [h1, h2, hcs]; ring
      rw [hid]
      have hcs_ineq : u' ^ 2 ≤ 2 * (u' + t * y) ^ 2 + 2 * (t * y) ^ 2 := by
        nlinarith [sq_nonneg (u' + 2 * t * y)]
      have htot : y ^ 2 + u' ^ 2 ≤ 2 * (1 + t ^ 2) * ((u' + t * y) ^ 2 + y ^ 2) := by
        have : (t * y) ^ 2 = t ^ 2 * y ^ 2 := mul_pow t y 2
        nlinarith [sq_nonneg t, sq_nonneg y, sq_nonneg (u' + t * y)]
      rw [one_div_mul_eq_div, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (1 + t ^ 2))]
      linarith
  have hK1_cont : Continuous (fun p : ℝ × ℝ => G (c * p.2, s * p.2 + c⁻¹ * p.1)) :=
    hG_cont.comp ((continuous_const.mul continuous_snd).prodMk
      ((continuous_const.mul continuous_snd).add (continuous_const.mul continuous_fst)))
  have hstep3 : impInt (fun y => impInt (fun u' => G (c * u', s * u' + c⁻¹ * y)))
      = impInt (fun u' => impInt (fun y => G (c * u', s * u' + c⁻¹ * y))) :=
    impInt_swap_of_sep_tail hM1 hK1_cont fun y u' => by
      have := hbd1 y u'
      have h1 : 0 * y + c * u' = c * u' := by ring
      have h2 : c⁻¹ * y + s * u' = s * u' + c⁻¹ * y := by ring
      rwa [h1, h2] at this
  -- Step 4: scale `y ↦ c⁻¹ * y` and shift `w ↦ v - s * u'` at fixed `u'`
  obtain ⟨M2, hM2, hbd2⟩ := sep_tail_linear_gauss hC hbd
    (a1 := c) (b1 := 0) (a2 := 0) (b2 := 1) (α := min (c ^ 2) 1)
    (lt_min (sq_pos_of_ne_zero hc) zero_lt_one) fun u' v => by
      have h1 : min (c ^ 2) 1 ≤ c ^ 2 := min_le_left _ _
      have h2 : min (c ^ 2) 1 ≤ 1 := min_le_right _ _
      have : (c * u' + 0 * v) ^ 2 + (0 * u' + 1 * v) ^ 2 = c ^ 2 * u' ^ 2 + v ^ 2 := by ring
      rw [this]; nlinarith [sq_nonneg u', sq_nonneg v]
  have hstep4 : ∀ u' : ℝ, impInt (fun y => G (c * u', s * u' + c⁻¹ * y))
      = |c| * impInt (fun v => G (c * u', v)) := by
    intro u'
    have hshift : impInt (fun w => G (c * u', s * u' + w)) = impInt (fun v => G (c * u', v)) := by
      have h := impInt_add_const_of_tail (f := fun v => G (c * u', v)) (s * u')
        (M := M2 / (1 + u' ^ 2)) (by positivity)
        (hG_cont.comp (continuous_const.prodMk continuous_id)) fun v => by
          have := hbd2 u' v; rw [div_div]; simpa [G] using this
      have heq : (fun w => G (c * u', s * u' + w)) = (fun w => G (c * u', w + s * u')) := by
        ext w; ring_nf
      rw [heq]; exact h
    have hw_int : ImpIntegrable (fun w => G (c * u', s * u' + w)) := by
      refine impIntegrable_of_tail_inv_sq (M := (M2 / (1 + u' ^ 2)) * (2 * (1 + (s * u') ^ 2)))
        (by positivity)
        (hG_cont.comp (continuous_const.prodMk (continuous_const.add continuous_id))) fun w => ?_
      have h1 : |G (c * u', s * u' + w)| ≤ (M2 / (1 + u' ^ 2)) / (1 + (s * u' + w) ^ 2) := by
        have := hbd2 u' (s * u' + w); rw [div_div]; simpa [G] using this
      have h2 : 1 + w ^ 2 ≤ 2 * (1 + (s * u') ^ 2) * (1 + (s * u' + w) ^ 2) := by
        have : w ^ 2 ≤ 2 * (s * u' + w) ^ 2 + 2 * (s * u') ^ 2 := by
          nlinarith [sq_nonneg (w + 2 * s * u')]
        nlinarith [sq_nonneg (s * u' + w), sq_nonneg (s * u')]
      calc
        |G (c * u', s * u' + w)| ≤ (M2 / (1 + u' ^ 2)) / (1 + (s * u' + w) ^ 2) := h1
        _ ≤ (M2 / (1 + u' ^ 2)) * (2 * (1 + (s * u') ^ 2)) / (1 + w ^ 2) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have hM2u : 0 ≤ M2 / (1 + u' ^ 2) := div_nonneg hM2 (by positivity)
              have hmul := mul_le_mul_of_nonneg_left h2 hM2u
              linarith
    have hsc := impInt_scale_nonzero (inv_ne_zero hc) hw_int
    rw [abs_inv, inv_inv, hshift] at hsc
    exact hsc
  -- Step 5: swap `(u', v)` and scale `u = c * u'`
  have hK2_cont : Continuous (fun p : ℝ × ℝ => |c| * G (c * p.1, p.2)) :=
    continuous_const.mul
      (hG_cont.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd))
  have hK2_bd : ∀ u' v, |(|c| * G (c * u', v))| ≤ (|c| * M2) / ((1 + u' ^ 2) * (1 + v ^ 2)) := by
    intro u' v
    rw [abs_mul, abs_abs]
    have := hbd2 u' v
    have h' : |G (c * u', v)| ≤ M2 / ((1 + u' ^ 2) * (1 + v ^ 2)) := by simpa [G] using this
    calc
      |c| * |G (c * u', v)| ≤ |c| * (M2 / ((1 + u' ^ 2) * (1 + v ^ 2))) :=
        mul_le_mul_of_nonneg_left h' (abs_nonneg c)
      _ = (|c| * M2) / ((1 + u' ^ 2) * (1 + v ^ 2)) := by ring
  have hpull_c : ∀ u' : ℝ, |c| * impInt (fun v => G (c * u', v))
      = impInt (fun v => |c| * G (c * u', v)) := by
    intro u'
    have hv_int : ImpIntegrable (fun v => G (c * u', v)) :=
      impIntegrable_of_tail_inv_sq (M := M2 / (1 + u' ^ 2)) (by positivity)
        (hG_cont.comp (continuous_const.prodMk continuous_id)) fun v => by
          have := hbd2 u' v; rw [div_div]; simpa [G] using this
    exact (impInt_eq_of_hasImpInt (hasImpInt_const_mul |c| (hasImpInt_impInt hv_int))).symm
  have hstep5a : impInt (fun u' => impInt (fun v => |c| * G (c * u', v)))
      = impInt (fun v => impInt (fun u' => |c| * G (c * u', v))) :=
    impInt_swap_of_sep_tail (by positivity) hK2_cont hK2_bd
  obtain ⟨M3, hM3, hbd3⟩ := sep_tail_linear_gauss hC hbd
    (a1 := 1) (b1 := 0) (a2 := 0) (b2 := 1) (α := 1) zero_lt_one fun u v => by
      have : (1 * u + 0 * v) ^ 2 + (0 * u + 1 * v) ^ 2 = u ^ 2 + v ^ 2 := by ring
      rw [this]; linarith
  have hstep5b : ∀ v : ℝ, impInt (fun u' => |c| * G (c * u', v)) = impInt (fun u => G (u, v)) := by
    intro v
    have hu_int : ImpIntegrable (fun u => G (u, v)) :=
      impIntegrable_of_tail_inv_sq (M := M3 / (1 + v ^ 2)) (by positivity)
        (hG_cont.comp (continuous_id.prodMk continuous_const)) fun u => by
          have := hbd3 u v; rw [div_div, mul_comm (1 + v ^ 2)]; simpa [G] using this
    exact impInt_eq_of_hasImpInt (hasImpInt_scale_nonzero hc (hasImpInt_impInt hu_int))
  have hstep5c : impInt (fun v => impInt (fun u => G (u, v)))
      = impInt (fun u => impInt (fun v => G (u, v))) :=
    (impInt_swap_of_sep_tail hM3 hG_cont fun u v => by simpa [G] using hbd3 u v).symm
  calc
    impInt (fun x => impInt (fun y => G (c * x - s * y, s * x + c * y)))
        = impInt (fun y => impInt (fun x => G (c * x - s * y, s * x + c * y))) := hstep1
    _ = impInt (fun y => impInt (fun u' => G (c * u', s * u' + c⁻¹ * y))) := by
          congr 1; ext y; exact hstep2 y
    _ = impInt (fun u' => impInt (fun y => G (c * u', s * u' + c⁻¹ * y))) := hstep3
    _ = impInt (fun u' => |c| * impInt (fun v => G (c * u', v))) := by
          congr 1; ext u'; exact hstep4 u'
    _ = impInt (fun u' => impInt (fun v => |c| * G (c * u', v))) := by
          congr 1; ext u'; exact hpull_c u'
    _ = impInt (fun v => impInt (fun u' => |c| * G (c * u', v))) := hstep5a
    _ = impInt (fun v => impInt (fun u => G (u, v))) := by
          congr 1; ext v; exact hstep5b v
    _ = impInt (fun u => impInt (fun v => G (u, v))) := hstep5c

/-- 2D Givens rotation invariance of standard bivariate Gaussian `g1E × g1E`. -/
lemma g2E_givens {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) {F : ℝ × ℝ → ℝ} {C : ℝ} {m : ℕ}
    (hF : Continuous F) (hC : 0 ≤ C)
    (hbd : ∀ u v, |F (u, v)| ≤ C * (1 + |u|) ^ m * (1 + |v|) ^ m) :
    g1E (fun x => g1E (fun y => F (c * x - s * y, s * x + c * y)))
      = g1E (fun x => g1E (fun y => F (x, y))) := by
  by_cases hc : c = 0
  · subst hc
    have hs_sq : s ^ 2 = 1 := by linarith
    rcases sq_eq_one_iff.mp hs_sq with rfl | rfl
    · have h1 : (fun x => g1E (fun y => F (0 * x - 1 * y, 1 * x + 0 * y)))
          = (fun x => g1E (fun y => F (-y, x))) := by ext x; congr 1; ext y; ring_nf
      rw [h1]
      have hswap := g1E_swap (F := fun p : ℝ × ℝ => F (-p.2, p.1)) (C := C) (m := m)
        (hF.comp (continuous_snd.neg.prodMk continuous_fst)) hC fun x y => by
          have := hbd (-y) x; rw [abs_neg] at this; linarith
      rw [hswap]
      have hneg := g1E_neg_arg (f := fun y => g1E (fun x => F (y, x)))
        ⟨continuous_g1E_param (F := fun p : ℝ × ℝ => F (p.1, p.2))
          (B := fun y => C * (1 + |y|) ^ m) (m := m)
          hF (continuous_const.mul ((continuous_const.add continuous_abs).pow m))
          (fun _ => by positivity) (fun y x => hbd y x),
          C * g1E (fun x => (1 + |x|) ^ m), m,
          mul_nonneg hC
            (g1E_nonneg (polyGrowth1_pow (polyGrowth1_add (polyGrowth1_const 1) polyGrowth1_abs) m)
            (fun _ => by positivity)), fun y => by
            have hfy : PolyGrowth1 (fun x => F (y, x)) :=
              ⟨hF.comp (continuous_const.prodMk continuous_id), C * (1 + |y|) ^ m, m, by positivity,
                fun x => hbd y x⟩
            have := isLaw1_g1E.abs_eval_le hfy (by positivity) (fun x => hbd y x)
            linarith⟩
      exact hneg
    · have h1 : (fun x => g1E (fun y => F (0 * x - (-1) * y, (-1) * x + 0 * y)))
          = (fun x => g1E (fun y => F (y, -x))) := by ext x; congr 1; ext y; ring_nf
      rw [h1]
      have hswap := g1E_swap (F := fun p : ℝ × ℝ => F (p.2, -p.1)) (C := C) (m := m)
        (hF.comp (continuous_snd.prodMk continuous_fst.neg)) hC fun x y => by
          have := hbd y (-x); rw [abs_neg] at this; linarith
      rw [hswap]
      congr 1; ext y
      refine g1E_neg_arg ⟨hF.comp (continuous_const.prodMk continuous_id),
        C * (1 + |y|) ^ m, m, by positivity, fun x => hbd y x⟩
  · let L : ℝ := 1 + |c| + |s|
    have hF_rot_cont : Continuous (fun p : ℝ × ℝ => F (c * p.1 - s * p.2, s * p.1 + c * p.2)) :=
      hF.comp
        (((continuous_const.mul continuous_fst).sub (continuous_const.mul continuous_snd)).prodMk
        ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)))
    have hF_rot_bd : ∀ x y, |F (c * x - s * y, s * x + c * y)|
        ≤ (C * L ^ (2 * m)) * (1 + |x|) ^ (2 * m) * (1 + |y|) ^ (2 * m) := by
      intro x y
      have h1 : 1 + |c * x - s * y| ≤ L * (1 + |x|) * (1 + |y|) := by
        have htri : |c * x - s * y| ≤ |c| * |x| + |s| * |y| := by
          rw [← abs_mul, ← abs_mul]; exact abs_sub (c * x) (s * y)
        have hxy : 0 ≤ |x| * |y| := mul_nonneg (abs_nonneg x) (abs_nonneg y)
        dsimp [L]; nlinarith [abs_nonneg c, abs_nonneg s, abs_nonneg x, abs_nonneg y]
      have h2 : 1 + |s * x + c * y| ≤ L * (1 + |x|) * (1 + |y|) := by
        have htri : |s * x + c * y| ≤ |s| * |x| + |c| * |y| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le (s * x) (c * y)
        have hxy : 0 ≤ |x| * |y| := mul_nonneg (abs_nonneg x) (abs_nonneg y)
        dsimp [L]; nlinarith [abs_nonneg c, abs_nonneg s, abs_nonneg x, abs_nonneg y]
      have hp1 : (1 + |c * x - s * y|) ^ m ≤ L ^ m * (1 + |x|) ^ m * (1 + |y|) ^ m := by
        calc
          (1 + |c * x - s * y|) ^ m ≤ (L * (1 + |x|) * (1 + |y|)) ^ m :=
            pow_le_pow_left₀ (by linarith [abs_nonneg (c * x - s * y)]) h1 m
          _ = L ^ m * (1 + |x|) ^ m * (1 + |y|) ^ m := by rw [mul_pow, mul_pow]
      have hp2 : (1 + |s * x + c * y|) ^ m ≤ L ^ m * (1 + |x|) ^ m * (1 + |y|) ^ m := by
        calc
          (1 + |s * x + c * y|) ^ m ≤ (L * (1 + |x|) * (1 + |y|)) ^ m :=
            pow_le_pow_left₀ (by linarith [abs_nonneg (s * x + c * y)]) h2 m
          _ = L ^ m * (1 + |x|) ^ m * (1 + |y|) ^ m := by rw [mul_pow, mul_pow]
      have hmul := mul_le_mul hp1 hp2 (by positivity) (by positivity)
      have hpow2 : ∀ t : ℝ, t ^ m * t ^ m = t ^ (2 * m) := fun t => by rw [← pow_add, two_mul]
      calc
        |F (c * x - s * y, s * x + c * y)|
            ≤ C * ((1 + |c * x - s * y|) ^ m * (1 + |s * x + c * y|) ^ m) := by
              have := hbd (c * x - s * y) (s * x + c * y); linarith
        _ ≤ C * ((L ^ m * (1 + |x|) ^ m * (1 + |y|) ^ m) *
          (L ^ m * (1 + |x|) ^ m * (1 + |y|) ^ m)) :=
              mul_le_mul_of_nonneg_left hmul hC
        _ = C * (L ^ m * L ^ m) * ((1 + |x|) ^ m * (1 + |x|) ^ m) *
          ((1 + |y|) ^ m * (1 + |y|) ^ m) := by ring
        _ = (C * L ^ (2 * m)) * (1 + |x|) ^ (2 * m) * (1 + |y|) ^ (2 * m) := by
          rw [hpow2, hpow2, hpow2]
    rw [g1E_g1E_eq_impInt hF_rot_cont (by positivity) hF_rot_bd,
        g1E_g1E_eq_impInt hF hC hbd]
    congr 1
    have hgw :
      (fun x => impInt (fun y => F (c * x - s * y, s * x + c * y) * gaussWeight x * gaussWeight y))
        = (fun x => impInt (fun y => F (c * x - s * y, s * x + c * y)
            * gaussWeight (c * x - s * y) * gaussWeight (s * x + c * y))) := by
      ext x; congr 1; ext y
      rw [mul_assoc, mul_assoc, gaussWeight_rot hcs x y]
    rw [hgw]
    exact impInt_rot_nonzero hc hcs hF hC hbd

/-! ### Orthogonal Matrices, Givens Matrices, `gaussStdE_orth`, `gaussStdE_dot`, and Givens QR -/

lemma polyGrowth_comp_mulVec {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    {f : (Fin d → ℝ) → ℝ} (hf : PolyGrowth d f) :
    PolyGrowth d (fun u => f (A.mulVec u)) := by
  rcases hf with ⟨hfc, C, m, hC, hbd⟩
  have hmv_cont : Continuous (fun u : Fin d → ℝ => A.mulVec u) := by
    refine continuous_pi fun i => ?_
    change Continuous (fun u : Fin d → ℝ => ∑ j : Fin d, A i j * u j)
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
  let CA : ℝ := ∏ i : Fin d, (1 + ∑ j : Fin d, |A i j|) ^ m
  have hCA : 0 ≤ CA := Finset.prod_nonneg fun i _ =>
    pow_nonneg (by
      linarith [Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => abs_nonneg (A i j))]) m
  refine ⟨hfc.comp hmv_cont, C * CA, m * d, mul_nonneg hC hCA, fun u => ?_⟩
  have hrow : ∀ i : Fin d,
    (1 + |(A.mulVec u) i|) ^ m ≤ (1 + ∑ j : Fin d, |A i j|) ^ m * prodPoly m u := by
    intro i
    have h1 : |(A.mulVec u) i| ≤ (∑ j : Fin d, |A i j|) * prodPoly 1 u := by
      calc
        |∑ j : Fin d, A i j * u j| ≤ ∑ j : Fin d, |A i j * u j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin d, |A i j| * |u j| := by simp [abs_mul]
        _ ≤ ∑ j : Fin d, |A i j| * prodPoly 1 u :=
              Finset.sum_le_sum fun j _ =>
                mul_le_mul_of_nonneg_left (abs_apply_le_prodPoly_one u j) (abs_nonneg _)
        _ = (∑ j : Fin d, |A i j|) * prodPoly 1 u := by rw [← Finset.sum_mul]
    have h2 : 1 + |(A.mulVec u) i| ≤ (1 + ∑ j : Fin d, |A i j|) * prodPoly 1 u := by
      have hle1 := one_le_prodPoly 1 u
      have hsnn : 0 ≤ ∑ j : Fin d, |A i j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      nlinarith
    calc
      (1 + |(A.mulVec u) i|) ^ m ≤ ((1 + ∑ j : Fin d, |A i j|) * prodPoly 1 u) ^ m :=
        pow_le_pow_left₀ (by linarith [abs_nonneg ((A.mulVec u) i)]) h2 m
      _ = (1 + ∑ j : Fin d, |A i j|) ^ m * (prodPoly 1 u) ^ m := mul_pow _ _ m
      _ = (1 + ∑ j : Fin d, |A i j|) ^ m * prodPoly m u := by rw [prodPoly_pow, one_mul]
  have hprod : prodPoly m (A.mulVec u) ≤ CA * prodPoly (m * d) u := by
    calc
      prodPoly m (A.mulVec u) ≤ ∏ i : Fin d, ((1 + ∑ j : Fin d, |A i j|) ^ m * prodPoly m u) :=
        Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => hrow i)
      _ = CA * ∏ _i : Fin d, prodPoly m u := Finset.prod_mul_distrib
      _ = CA * (prodPoly m u) ^ d := by simp
      _ = CA * prodPoly (m * d) u := by rw [prodPoly_pow]
  calc
    |f (A.mulVec u)| ≤ C * prodPoly m (A.mulVec u) := hbd (A.mulVec u)
    _ ≤ C * (CA * prodPoly (m * d) u) := mul_le_mul_of_nonneg_left hprod hC
    _ = C * CA * prodPoly (m * d) u := by ring

/-- Givens rotation matrix acting on coordinates `(i, j)` (`i ≠ j`) with `(c, -s; s, c)`. -/
def givensMatrix {d : ℕ} [DecidableEq (Fin d)] (i j : Fin d) (c s : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  fun r k =>
    if r = i then (if k = i then c else if k = j then -s else 0)
    else if r = j then (if k = i then s else if k = j then c else 0)
    else if r = k then 1 else 0

lemma givensMatrix_mulVec {d : ℕ} {i j : Fin d} (hij : i ≠ j) (c s : ℝ) (u : Fin d → ℝ) :
    (givensMatrix i j c s).mulVec u =
      fun r => if r = i then c * u i - s * u j
               else if r = j then s * u i + c * u j
               else u r := by
  ext r
  simp only [Matrix.mulVec, dotProduct, givensMatrix]
  by_cases hri : r = i
  · rw [hri]
    simp only [↓reduceIte]
    rw [Finset.sum_eq_add i j hij (fun k _ ⟨hki, hkj⟩ => by simp [hki, hkj])
      (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
    simp [hij.symm]; ring
  · by_cases hrj : r = j
    · rw [hrj]
      simp only [hij.symm, ↓reduceIte]
      rw [Finset.sum_eq_add i j hij (fun k _ ⟨hki, hkj⟩ => by simp [hki, hkj])
        (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
      simp [hij.symm]
    · simp only [hri, hrj, ↓reduceIte]
      rw [Finset.sum_eq_single r (fun k _ hkr => by simp [hkr.symm]) (fun h =>
        absurd (Finset.mem_univ r) h)]
      simp

lemma givensMatrix_orth {d : ℕ} {i j : Fin d} (hij : i ≠ j) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    (givensMatrix i j c s)ᵀ * givensMatrix i j c s = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, givensMatrix]
  by_cases ha : a = i
  · rw [ha]
    by_cases hb : b = i
    · rw [hb]
      rw [Finset.sum_eq_add i j hij (fun r _ ⟨hri, hrj⟩ => by simp [hri, hrj])
        (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
      simp [hij.symm]; linarith
    · by_cases hbj : b = j
      · rw [hbj]
        rw [Finset.sum_eq_add i j hij (fun r _ ⟨hri, hrj⟩ => by simp [hri, hrj])
          (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
        simp [hij, hij.symm]; ring
      · rw [ite_eq_right (Ne.symm hb)]
        refine Finset.sum_eq_zero fun r _ => ?_
        by_cases hri : r = i
        · rw [hri]; simp [hb, hbj]
        · by_cases hrj : r = j
          · rw [hrj]; simp [hij.symm, hb, hbj]
          · simp [hri, hrj]
  · by_cases haj : a = j
    · rw [haj]
      by_cases hbi : b = i
      · rw [hbi]
        rw [Finset.sum_eq_add i j hij (fun r _ ⟨hri, hrj⟩ => by simp [hri, hrj])
          (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
        simp [hij.symm]; ring
      · by_cases hbj : b = j
        · rw [hbj]
          rw [Finset.sum_eq_add i j hij (fun r _ ⟨hri, hrj⟩ => by simp [hri, hrj])
            (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
          simp [hij.symm]; linarith
        · rw [ite_eq_right (Ne.symm hbj)]
          refine Finset.sum_eq_zero fun r _ => ?_
          by_cases hri : r = i
          · rw [hri]; simp [hbi, hbj]
          · by_cases hrj : r = j
            · rw [hrj]; simp [hij.symm, hbi, hbj]
            · simp [hri, hrj]
    · rw [Finset.sum_eq_single a (fun r _ hra => by
            by_cases hri : r = i
            · rw [hri]; simp [ha, haj]
            · by_cases hrj : r = j
              · rw [hrj]; simp [hij.symm, ha, haj]
              · simp [hri, hrj, hra])
          (fun h => absurd (Finset.mem_univ a) h)]
      simp [ha, haj]

lemma exists_perm_zero_one {d : ℕ} {i j : Fin (d + 2)} (hij : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin (d + 2)), σ 0 = i ∧ σ 1 = j := by
  let σ₁ : Equiv.Perm (Fin (d + 2)) := Equiv.swap 0 i
  let j₁ : Fin (d + 2) := σ₁.symm j
  have hj₁0 : j₁ ≠ 0 := by
    intro h
    have : σ₁ j₁ = σ₁ 0 := congrArg σ₁ h
    simp [j₁, σ₁] at this
    exact hij this.symm
  have h01 : (0 : Fin (d + 2)) ≠ 1 := fun h => by have := congrArg Fin.val h; simp at this
  refine ⟨σ₁ * Equiv.swap 1 j₁, ?_, ?_⟩
  · simp only [Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne h01 hj₁0.symm]
    simp [σ₁]
  · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    simp [j₁]

/-- Givens rotation invariance on coordinates `(0, 1)` of `gaussStdE (d + 2)`. -/
lemma gaussStdE_givens_zero_one {d : ℕ} {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    {f : (Fin (d + 2) → ℝ) → ℝ} (hf : PolyGrowth (d + 2) f) :
    gaussStdE (d + 2) (fun u => f ((givensMatrix (0 : Fin (d + 2)) 1 c s).mulVec u))
      = gaussStdE (d + 2) f := by
  rcases hf with ⟨hfc, C, m, hC, hbd⟩
  have h01 : (0 : Fin (d + 2)) ≠ 1 := fun h => by have := congrArg Fin.val h; simp at this
  have hcons : Continuous (fun p : (ℝ × ℝ) × (Fin d → ℝ) =>
      Fin.cons (α := fun _ => ℝ) p.1.1 (Fin.cons (α := fun _ => ℝ) p.1.2 p.2)) :=
    continuous_fin_cons (f := fun p : (ℝ × ℝ) × (Fin d → ℝ) => p.1.1)
      (g := fun p => Fin.cons (α := fun _ => ℝ) p.1.2 p.2)
      (continuous_fst.comp continuous_fst)
      (continuous_fin_cons (f := fun p : (ℝ × ℝ) × (Fin d → ℝ) => p.1.2)
        (g := fun p => p.2) (continuous_snd.comp continuous_fst) continuous_snd)
  have hG := continuous_piE_param isLaw1_g1E
    (F := fun p : (ℝ × ℝ) × (Fin d → ℝ) => f (Fin.cons p.1.1 (Fin.cons p.1.2 p.2)))
    (B := fun p : ℝ × ℝ => C * (1 + |p.1|) ^ m * (1 + |p.2|) ^ m) (m := m)
    (hfc.comp hcons)
    ((continuous_const.mul ((continuous_const.add (continuous_abs.comp continuous_fst)).pow m)).mul
      ((continuous_const.add (continuous_abs.comp continuous_snd)).pow m))
    (fun _ => by positivity) fun p v => by
      have := hbd (Fin.cons p.1 (Fin.cons p.2 v))
      rw [prodPoly_cons, prodPoly_cons] at this; linarith
  have hM1_nn : 0 ≤ g1E (fun t => (1 + |t|) ^ m) :=
    g1E_nonneg (polyGrowth1_pow (polyGrowth1_add (polyGrowth1_const 1) polyGrowth1_abs) m)
      (fun _ => by positivity)
  have hrot_cons : ∀ (x₀ x₁ : ℝ) (v : Fin d → ℝ),
      (givensMatrix (0 : Fin (d + 2)) 1 c s).mulVec (Fin.cons x₀ (Fin.cons x₁ v))
        = Fin.cons (c * x₀ - s * x₁) (Fin.cons (s * x₀ + c * x₁) v) := by
    intro x₀ x₁ v
    rw [givensMatrix_mulVec h01]
    ext r
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) r
    · simp
    · simp [h01.symm]
    · have hne0 : k.succ.succ ≠ (0 : Fin (d + 2)) := Fin.succ_ne_zero _
      have hne1 : k.succ.succ ≠ (1 : Fin (d + 2)) := fun h => by
        have hv := congrArg Fin.val h; simp at hv
      simp [hne0, hne1]
  unfold gaussStdE
  change g1E (fun x₀ => g1E (fun x₁ => piE g1E d (fun v =>
      f ((givensMatrix (0 : Fin (d + 2)) 1 c s).mulVec (Fin.cons x₀ (Fin.cons x₁ v))))))
    = g1E (fun x₀ => g1E (fun x₁ => piE g1E d (fun v => f (Fin.cons x₀ (Fin.cons x₁ v)))))
  have hrew : (fun x₀ => g1E (fun x₁ => piE g1E d (fun v =>
        f ((givensMatrix (0 : Fin (d + 2)) 1 c s).mulVec (Fin.cons x₀ (Fin.cons x₁ v))))))
      = (fun x₀ => g1E (fun x₁ => piE g1E d (fun v =>
        f (Fin.cons (c * x₀ - s * x₁) (Fin.cons (s * x₀ + c * x₁) v))))) := by
    ext x₀; congr 1; ext x₁; congr 1; ext v; rw [hrot_cons]
  rw [hrew]
  exact g2E_givens hcs hG.1 (mul_nonneg (pow_nonneg hM1_nn d) hC) fun x y => by
    have := hG.2 (x, y); linarith

/-- Givens rotation invariance on arbitrary coordinates `(i, j)` (`i ≠ j`) of `gaussStdE d`. -/
lemma gaussStdE_givens {d : ℕ} {i j : Fin d} (hij : i ≠ j) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    {f : (Fin d → ℝ) → ℝ} (hf : PolyGrowth d f) :
    gaussStdE d (fun u => f ((givensMatrix i j c s).mulVec u)) = gaussStdE d f := by
  match d with
  | 0 => exact Fin.elim0 i
  | 1 => exact absurd (Subsingleton.elim i j) hij
  | d' + 2 =>
    obtain ⟨σ, hσ0, hσ1⟩ := exists_perm_zero_one hij
    have h01 : (0 : Fin (d' + 2)) ≠ 1 := fun h => by have := congrArg Fin.val h; simp at this
    have hconj : ∀ u : Fin (d' + 2) → ℝ,
        (givensMatrix i j c s).mulVec (u ∘ σ.symm)
          = ((givensMatrix (0 : Fin (d' + 2)) 1 c s).mulVec u) ∘ σ.symm := by
      intro u
      rw [givensMatrix_mulVec hij, givensMatrix_mulVec h01]
      ext r
      simp only [Function.comp_apply]
      have hs0 : σ.symm i = 0 := by rw [← hσ0, Equiv.symm_apply_apply]
      have hs1 : σ.symm j = 1 := by rw [← hσ1, Equiv.symm_apply_apply]
      by_cases hri : r = i
      · subst hri; simp [hs0, hs1]
      · by_cases hrj : r = j
        · subst hrj; simp [hri, hs0, hs1, h01.symm]
        · have hne0 : σ.symm r ≠ 0 := fun h => hri (by rw [← hσ0, ← h, Equiv.apply_symm_apply])
          have hne1 : σ.symm r ≠ 1 := fun h => hrj (by rw [← hσ1, ← h, Equiv.apply_symm_apply])
          simp [hri, hrj, hne0, hne1]
    have h1 := piE_perm isLaw1_g1E law1Swap_g1E_g1E σ.symm
      (polyGrowth_comp_mulVec (givensMatrix i j c s) hf)
    have h2 : (fun u => f ((givensMatrix i j c s).mulVec (u ∘ σ.symm)))
        = (fun u => f (((givensMatrix (0 : Fin (d' + 2)) 1 c s).mulVec u) ∘ σ.symm)) := by
      ext u; rw [hconj]
    unfold gaussStdE
    rw [← h1, h2]
    have h3 := gaussStdE_givens_zero_one hcs (polyGrowth_comp_perm σ.symm hf)
    unfold gaussStdE at h3
    rw [h3]
    exact piE_perm isLaw1_g1E law1Swap_g1E_g1E σ.symm hf

/-- Single-coordinate sign-flip invariance of `gaussStdE d`. -/
def signFlipMatrix {d : ℕ} [DecidableEq (Fin d)] (i : Fin d) : Matrix (Fin d) (Fin d) ℝ :=
  fun r k => if r = k then (if r = i then -1 else 1) else 0

lemma signFlipMatrix_mulVec {d : ℕ} (i : Fin d) (u : Fin d → ℝ) :
    (signFlipMatrix i).mulVec u = fun r => if r = i then -u i else u r := by
  ext r
  simp only [Matrix.mulVec, dotProduct, signFlipMatrix]
  rw [Finset.sum_eq_single r (fun k _ hkr => by simp [hkr.symm]) (fun h =>
    absurd (Finset.mem_univ r) h)]
  by_cases hri : r = i
  · subst hri; simp
  · simp [hri]

lemma signFlipMatrix_orth {d : ℕ} (i : Fin d) : (signFlipMatrix i)ᵀ * signFlipMatrix i = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, signFlipMatrix]
  rw [Finset.sum_eq_single a (fun r _ hra => by simp [hra]) (fun h => absurd (Finset.mem_univ a) h)]
  by_cases hab : a = b
  · subst hab; by_cases hai : a = i <;> simp [hai]
  · simp [hab]

lemma gaussStdE_signFlip_zero {d : ℕ} {f : (Fin (d + 1) → ℝ) → ℝ} (hf : PolyGrowth (d + 1) f) :
    gaussStdE (d + 1) (fun u => f ((signFlipMatrix (0 : Fin (d + 1))).mulVec u))
      = gaussStdE (d + 1) f := by
  have hcons : ∀ (x : ℝ) (v : Fin d → ℝ),
      (signFlipMatrix (0 : Fin (d + 1))).mulVec (Fin.cons x v) = Fin.cons (-x) v := by
    intro x v; rw [signFlipMatrix_mulVec]; ext r
    refine Fin.cases (by simp) (fun j => by simp [Fin.succ_ne_zero]) r
  unfold gaussStdE
  change g1E (fun x =>
    piE g1E d (fun v => f ((signFlipMatrix (0 : Fin (d + 1))).mulVec (Fin.cons x v))))
    = g1E (fun x => piE g1E d (fun v => f (Fin.cons x v)))
  have hrew :
    (fun x => piE g1E d (fun v => f ((signFlipMatrix (0 : Fin (d + 1))).mulVec (Fin.cons x v))))
      = (fun x => piE g1E d (fun v => f (Fin.cons (-x) v))) := by
    ext x; congr 1; ext v; rw [hcons]
  rw [hrew]
  exact g1E_neg_arg (polyGrowth1_piE_cons isLaw1_g1E hf)

/-- Right-orthogonal matrices satisfy `Q * Qᵀ = 1` whenever `Qᵀ * Q = 1`. -/
lemma orth_mul_transpose {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Qᵀ * Q = 1) :
    Q * Qᵀ = 1 :=
  mul_eq_one_comm.mp hQ

/-- Orthogonal matrices preserve `dot` and `sqNorm`. -/
lemma dot_mulVec_orth {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Qᵀ * Q = 1) (u v : Fin d → ℝ) :
    dot (Q.mulVec u) (Q.mulVec v) = dot u v := by
  change (Q.mulVec u) ⬝ᵥ (Q.mulVec v) = u ⬝ᵥ v
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hQ,
    Matrix.one_mulVec]

lemma sqNorm_mulVec_orth {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Qᵀ * Q = 1) (u : Fin d → ℝ) :
    sqNorm (Q.mulVec u) = sqNorm u := by
  rw [sqNorm_eq_dot, sqNorm_eq_dot]; exact dot_mulVec_orth hQ u u

/-- Product of two orthogonal matrices is orthogonal. -/
lemma orth_mul {d : ℕ} {Q₁ Q₂ : Matrix (Fin d) (Fin d) ℝ}
    (h1 : Q₁ᵀ * Q₁ = 1) (h2 : Q₂ᵀ * Q₂ = 1) :
    (Q₁ * Q₂)ᵀ * (Q₁ * Q₂) = 1 := by
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q₁ᵀ Q₁ Q₂, h1, Matrix.one_mul, h2]

/-- Givens zeroing of row 0 of an orthogonal `(d+1) × (d+1)` matrix while preserving `gaussStdE`. -/
lemma gaussStdE_zero_row0_step {d : ℕ} :
    ∀ (m : ℕ), m ≤ d → ∀ (Q : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ),
      Qᵀ * Q = 1 →
      ∀ {f : (Fin (d + 1) → ℝ) → ℝ}, PolyGrowth (d + 1) f →
        ∃ Q' : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ,
          Q'ᵀ * Q' = 1 ∧
          (∀ j : Fin d, j.val < m → Q' 0 j.succ = 0) ∧
          gaussStdE (d + 1) (fun u => f (Q'.mulVec u)) = gaussStdE (d + 1) (fun u => f (Q.mulVec u))
  | 0, _hm, Q, hQ, _, _ => ⟨Q, hQ, fun j hj => absurd hj (Nat.not_lt_zero _), rfl⟩
  | m + 1, hm, Q, hQ, f, hf => by
    obtain ⟨Q1, hQ1, hzero1, hE1⟩ := gaussStdE_zero_row0_step m (Nat.le_of_succ_le hm) Q hQ hf
    let k : Fin (d + 1) := ⟨m + 1, by omega⟩
    have h0k : (0 : Fin (d + 1)) ≠ k := fun h => by have := congrArg Fin.val h; simp [k] at this
    let a : ℝ := Q1 0 0
    let b : ℝ := Q1 0 k
    by_cases hr : a ^ 2 + b ^ 2 = 0
    · have hb0 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      refine ⟨Q1, hQ1, fun j hj => ?_, hE1⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · exact hzero1 j hlt
      · have hjk : j.succ = k := Fin.ext (by simp [k, heq])
        rw [hjk]; exact hb0
    · have hr_pos : 0 < Real.sqrt (a ^ 2 + b ^ 2) :=
        Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hr))
      let r : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
      let c : ℝ := a / r
      let s : ℝ := b / r
      have hcs : c ^ 2 + s ^ 2 = 1 := by
        dsimp [c, s, r]
        rw [div_pow, div_pow, ← add_div, Real.sq_sqrt (by positivity)]
        exact div_self hr
      let G := givensMatrix (0 : Fin (d + 1)) k c s
      have hG_orth : Gᵀ * G = 1 := givensMatrix_orth h0k hcs
      refine ⟨Q1 * G, orth_mul hQ1 hG_orth, fun j hj => ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · have hne0 : j.succ ≠ (0 : Fin (d + 1)) := Fin.succ_ne_zero _
          have hnek : j.succ ≠ k := fun h => by
            have := congrArg Fin.val h; simp [k] at this; omega
          simp only [Matrix.mul_apply, G, givensMatrix]
          rw [Finset.sum_eq_single j.succ (fun l _ hlj => by
                by_cases hl0 : l = 0
                · subst hl0; simp [hne0, hnek]
                · by_cases hlk : l = k
                  · subst hlk; simp [hl0, hne0, hnek]
                  · simp [hl0, hlk, hlj])
              (fun h => absurd (Finset.mem_univ _) h)]
          simp [hne0, hnek, hzero1 j hlt]
        · have hjk : j.succ = k := Fin.ext (by simp [k, heq])
          rw [hjk]
          simp only [Matrix.mul_apply, G, givensMatrix]
          rw [Finset.sum_eq_add (0 : Fin (d + 1)) k h0k (fun l _ ⟨hl0, hlk⟩ => by simp [hl0, hlk])
            (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
          simp only [↓reduceIte, h0k.symm]
          dsimp [a, b, c, s]
          field_simp [hr_pos.ne']; ring
      · have hcomp : (fun u => f ((Q1 * G).mulVec u)) = (fun u => f (Q1.mulVec (G.mulVec u))) := by
          ext u; rw [Matrix.mulVec_mulVec]
        rw [hcomp, gaussStdE_givens h0k hcs (polyGrowth_comp_mulVec Q1 hf), hE1]

/-- Orthogonal invariance of standard multivariate Gaussian `gaussStdE d`:
    for any `Q : Matrix (Fin d) (Fin d) ℝ` with `Qᵀ * Q = 1`, `E[f(Q G)] = E[f(G)]`. -/
lemma gaussStdE_orth :
    ∀ {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}, Qᵀ * Q = 1 →
      ∀ {f : (Fin d → ℝ) → ℝ}, PolyGrowth d f →
        gaussStdE d (fun u => f (Q.mulVec u)) = gaussStdE d f
  | 0, Q, _, f, _ => by
    simp only [gaussStdE, piE]
    congr 1; ext i; exact Fin.elim0 i
  | d + 1, Q, hQ, f, hf => by
    obtain ⟨Q1, hQ1, hzero1, hE1⟩ := gaussStdE_zero_row0_step d le_rfl Q hQ hf
    -- `Q1 0 0` is `±1` since row 0 of `Q1` has unit norm
    have hrow0 : (Q1 0 0) ^ 2 = 1 := by
      have hQQ : (Q1 * Q1ᵀ) 0 0 = 1 := by rw [orth_mul_transpose hQ1]; simp
      simp only [Matrix.mul_apply, Matrix.transpose_apply] at hQQ
      rw [Fin.sum_univ_succ] at hQQ
      have hrest : ∑ j : Fin d, Q1 0 j.succ * Q1 0 j.succ = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hzero1 j j.isLt]; ring
      rw [hrest, add_zero, ← sq] at hQQ
      exact hQQ
    -- Ensure `(0, 0)` entry is `+1` via optional sign flip on coordinate 0
    have hex_Q2 : ∃ Q2 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ,
        Q2ᵀ * Q2 = 1 ∧ Q2 0 0 = 1 ∧ (∀ j : Fin d, Q2 0 j.succ = 0) ∧
        gaussStdE (d + 1) (fun u => f (Q2.mulVec u)) =
          gaussStdE (d + 1) (fun u => f (Q.mulVec u)) := by
      rcases sq_eq_one_iff.mp hrow0 with h1 | hm1
      · exact ⟨Q1, hQ1, h1, fun j => hzero1 j j.isLt, hE1⟩
      · let S := signFlipMatrix (0 : Fin (d + 1))
        refine ⟨Q1 * S, orth_mul hQ1 (signFlipMatrix_orth 0), ?_, ?_, ?_⟩
        · simp only [Matrix.mul_apply, S, signFlipMatrix]
          rw [Finset.sum_eq_single (0 : Fin (d + 1)) (fun l _ hl0 => by simp [hl0])
            (fun h => absurd (Finset.mem_univ _) h)]
          simp [hm1]
        · intro j
          simp only [Matrix.mul_apply, S, signFlipMatrix]
          rw [Finset.sum_eq_single j.succ (fun l _ hlj => by simp [hlj])
            (fun h => absurd (Finset.mem_univ _) h)]
          simp [Fin.succ_ne_zero, hzero1 j j.isLt]
        · have hcomp : (fun u => f ((Q1 * S).mulVec u)) = (fun u => f (Q1.mulVec (S.mulVec u))) :=
            by
            ext u; rw [Matrix.mulVec_mulVec]
          rw [hcomp, gaussStdE_signFlip_zero (polyGrowth_comp_mulVec Q1 hf), hE1]
    obtain ⟨Q2, hQ2, hQ2_00, hQ2_0j, hE2⟩ := hex_Q2
    -- Column 0 also has unit norm, so `Q2 i.succ 0 = 0` for all `i`
    have hQ2_i0 : ∀ i : Fin d, Q2 i.succ 0 = 0 := by
      have hcol0 : (Q2ᵀ * Q2) 0 0 = 1 := by rw [hQ2]; simp
      simp only [Matrix.mul_apply, Matrix.transpose_apply] at hcol0
      rw [Fin.sum_univ_succ, hQ2_00] at hcol0
      have hsum0 : ∑ i : Fin d, (Q2 i.succ 0) ^ 2 = 0 := by
        have : ∑ i : Fin d, Q2 i.succ 0 * Q2 i.succ 0 = 0 := by linarith
        simpa only [sq] using this
      intro i
      exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp
        hsum0 i (Finset.mem_univ i))
    let Qsub : Matrix (Fin d) (Fin d) ℝ := fun i j => Q2 i.succ j.succ
    have hQsub : Qsubᵀ * Qsub = 1 := by
      ext i j
      have h := congrFun (congrFun hQ2 i.succ) j.succ
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h ⊢
      rw [Fin.sum_univ_succ, hQ2_0j i, hQ2_0j j] at h
      simpa [Qsub, Fin.succ_inj] using h
    have hblock : ∀ (x : ℝ) (v : Fin d → ℝ),
        Q2.mulVec (Fin.cons x v) = Fin.cons x (Qsub.mulVec v) := by
      intro x v; ext r
      refine Fin.cases ?_ (fun i => ?_) r
      · simp only [Matrix.mulVec, dotProduct, Fin.cons_zero]
        rw [Fin.sum_univ_succ, hQ2_00]
        have hrest : ∑ j : Fin d, Q2 0 j.succ * v j = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [hQ2_0j j, zero_mul]
        simp [hrest]
      · simp only [Matrix.mulVec, dotProduct, Fin.cons_succ]
        rw [Fin.sum_univ_succ, hQ2_i0 i]
        simp [Qsub]
    rw [← hE2]
    unfold gaussStdE
    change g1E (fun x => piE g1E d (fun v => f (Q2.mulVec (Fin.cons x v))))
      = g1E (fun x => piE g1E d (fun v => f (Fin.cons x v)))
    congr 1; ext x
    have hrew : (fun v : Fin d → ℝ => f (Q2.mulVec (Fin.cons x v)))
        = (fun v => f (Fin.cons x (Qsub.mulVec v))) := by
      ext v; rw [hblock]
    rw [hrew]
    exact gaussStdE_orth hQsub (polyGrowth_cons_slice hf x)


end SolveAll.SubaggingOptimalSubsampleSize
end

end

end Papers.subagging_optimal_k
