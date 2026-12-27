module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Anytime Query Sub-Optimality of Non-Adaptive First-Order Algorithms in Stochastic
Least Squares",
Hexagon 2612.01041v1 (3 December 2026), https://hexagonmath.org/2612.01041v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/colt19-bad-queries-lean/tree/6737e036469fe5648da26345795f108d07ab140e
-/

public import Papers.colt19_bad_queries.Part05

/-!
# Anytime Query Sub-Optimality of Non-Adaptive First-Order Algorithms in Stochastic Least Squares
(Part 6)

Part 6 of 9 of the Lean 4 formalization of Hexagon `2612.01041v1`.
-/

namespace Papers.colt19_bad_queries

@[expose] public section

open scoped BigOperators Matrix
open Filter
namespace SolveAll.NonAdaptiveAlgorithmsQueryBadPoints

/-- Self-contained Hadamard Three-Lines Theorem for finite exponential sums
`f(s) = ∑_{i ∈ I} c_i * cexp (ω_i • s)` via the 5-point discrete Laplacian maximum principle! -/
theorem hadamard_three_lines_exp_sum {ι : Type*} (I : Finset ι)
    (c : ι → C2) (ω : ι → ℝ) {l u x₀ a b M : ℝ}
    (hlu : l < u) (hx_l : l ≤ x₀) (hx_u : x₀ ≤ u)
    (ha : 0 < a) (hb : 0 < b)
    (hstrip : ∀ x y : ℝ, l ≤ x → x ≤ u → (∑ i ∈ I, c i * cexp (ω i • (⟨x, y⟩ : C2))).norm ≤ M)
    (hleft : ∀ y : ℝ, (∑ i ∈ I, c i * cexp (ω i • (⟨l, y⟩ : C2))).norm ≤ a)
    (hright : ∀ y : ℝ, (∑ i ∈ I, c i * cexp (ω i • (⟨u, y⟩ : C2))).norm ≤ b) :
    (∑ i ∈ I, c i * cexp (ω i • (⟨x₀, 0⟩ : C2))).norm ≤
      rpowa a (1 - (x₀ - l) / (u - l)) * rpowa b ((x₀ - l) / (u - l)) := by
  let f : C2 → C2 := fun s => ∑ i ∈ I, c i * cexp (ω i • s)
  let α : ℝ := (rlog a - rlog b) / (u - l)
  let β : ℝ := -(u * rlog a - l * rlog b) / (u - l)
  have hlin_val : ∀ x : ℝ,
      rexp (β + α * x) =
        (rpowa a (1 - (x - l) / (u - l)) * rpowa b ((x - l) / (u - l)))⁻¹ := by
    intro x
    unfold rpowa
    rw [← rexp_add, ← rexp_neg]
    congr 1; simp only [α, β]
    field_simp [(sub_pos.mpr hlu).ne']; ring
  have hlin_max : ∀ x : ℝ, l ≤ x → x ≤ u → rexp (β + α * x) ≤ max a⁻¹ b⁻¹ := by
    intro x hxl hxu
    rw [hlin_val x]
    have hθ0 : 0 ≤ (x - l) / (u - l) := div_nonneg (by linarith) (sub_pos.mpr hlu).le
    have hθ1 : (x - l) / (u - l) ≤ 1 := (div_le_one (sub_pos.mpr hlu)).mpr (by linarith)
    have hmin : min a b ≤ rpowa a (1 - (x - l) / (u - l)) * rpowa b ((x - l) / (u - l)) := by
      have hm_pos : 0 < min a b := lt_min ha hb
      calc min a b =
        rpowa (min a b) (1 - (x - l) / (u - l)) * rpowa (min a b) ((x - l) / (u - l)) := by
            rw [← rpowa_add, sub_add_cancel, rpowa_one_exp hm_pos]
        _ ≤ rpowa a (1 - (x - l) / (u - l)) * rpowa b ((x - l) / (u - l)) :=
            mul_le_mul (rpowa_le_rpowa hm_pos (min_le_left _ _) (by linarith))
              (rpowa_le_rpowa hm_pos (min_le_right _ _) hθ0) (rpowa_pos _ _).le (rpowa_pos _ _).le
    have hinv := inv_anti₀ (lt_min ha hb) hmin
    have hinv_min : (min a b)⁻¹ = max a⁻¹ b⁻¹ := by
      by_cases hab : a ≤ b
      · rw [min_eq_left hab, max_eq_left (inv_anti₀ ha hab)]
      · push Not at hab
        rw [min_eq_right hab.le, max_eq_right (inv_anti₀ hb hab.le)]
    rwa [hinv_min] at hinv
  let Bmax : ℝ := max (l ^ 2) (u ^ 2)
  have hBmax_ge : ∀ x : ℝ, l ≤ x → x ≤ u → x ^ 2 ≤ Bmax := by
    intro x hxl hxu
    by_cases hx0 : 0 ≤ x
    · exact le_trans (by nlinarith) (le_max_right _ _)
    · exact le_trans (by nlinarith) (le_max_left _ _)
  have hfor_eps : ∀ ε : ℝ, 0 < ε →
      (f ⟨x₀, 0⟩).norm ≤
        rexp (ε * (Bmax - x₀ ^ 2)) *
          (rpowa a (1 - (x₀ - l) / (u - l)) * rpowa b ((x₀ - l) / (u - l))) := by
    intro ε hε
    let h : C2 → C2 := fun s => cexp (ε • (s * s) + α • s + C2.ofReal β) * f s
    have hh_norm : ∀ x y : ℝ,
        (h ⟨x, y⟩).norm = rexp (ε * (x ^ 2 - y ^ 2)) * rexp (β + α * x) * (f ⟨x, y⟩).norm := by
      intro x y
      simp only [h, C2.norm_mul, cNorm_cexp]
      have hre : (ε • ((⟨x, y⟩ : C2) * ⟨x, y⟩) + α • ⟨x, y⟩ + C2.ofReal β).re =
          ε * (x ^ 2 - y ^ 2) + (β + α * x) := by simp; ring
      rw [hre, rexp_add]
    let Medge : ℝ := max 1 (max a⁻¹ b⁻¹ * M)
    have hMedge_pos : 0 < Medge := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let R : ℝ := max 1 (Real.sqrt (rlog Medge / ε) + 1)
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hR_bound : rexp (-(ε * R ^ 2)) * (max a⁻¹ b⁻¹ * M) ≤ 1 := by
      have hR2 : rlog Medge / ε ≤ R ^ 2 := by
        have h1 : Real.sqrt (rlog Medge / ε) ≤ R := by
          have : Real.sqrt (rlog Medge / ε) + 1 ≤ R := le_max_right _ _
          linarith
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
        by_cases hlog : 0 ≤ rlog Medge / ε
        · rwa [Real.sq_sqrt hlog] at hsq
        · exact le_trans (le_of_not_ge hlog) (sq_nonneg R)
      have hmul : rlog Medge ≤ ε * R ^ 2 := by
        have := (div_le_iff₀ hε).mp hR2; linarith
      have hexp : Medge ≤ rexp (ε * R ^ 2) := by
        have := rexp_strictMono.monotone hmul
        rwa [rexp_rlog hMedge_pos] at this
      rw [rexp_neg]
      calc (rexp (ε * R ^ 2))⁻¹ * (max a⁻¹ b⁻¹ * M)
        ≤ (rexp (ε * R ^ 2))⁻¹ * Medge :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) (inv_nonneg.mpr (rexp_pos _).le)
        _ ≤ (rexp (ε * R ^ 2))⁻¹ * rexp (ε * R ^ 2) :=
            mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr (rexp_pos _).le)
        _ = 1 := inv_mul_cancel₀ (rexp_pos _).ne'
    have hbdry : ∀ x y : ℝ, l ≤ x → x ≤ u → -R ≤ y → y ≤ R →
        (x = l ∨ x = u ∨ y = -R ∨ y = R) → (h ⟨x, y⟩).norm ≤ rexp (ε * Bmax) := by
      intro x y hxl hxu _ _ hedge
      rw [hh_norm]
      have hx2 : x ^ 2 ≤ Bmax := hBmax_ge x hxl hxu
      rcases hedge with hxl_eq | hxu_eq | hy_bot | hy_top
      · rw [hxl_eq, hlin_val l]
        have hθ : (l - l) / (u - l) = 0 := by simp
        rw [hθ, sub_zero, rpowa_one_exp ha, rpowa_zero_exp, mul_one]
        have h1 : rexp (ε * (l ^ 2 - y ^ 2)) ≤ rexp (ε * Bmax) :=
          rexp_strictMono.monotone (by rw [hxl_eq] at hx2; nlinarith [sq_nonneg y])
        have h2 : a⁻¹ * (f ⟨l, y⟩).norm ≤ 1 := by
          calc a⁻¹ * (f ⟨l, y⟩).norm ≤ a⁻¹ * a :=
            mul_le_mul_of_nonneg_left (hleft y) (inv_nonneg.mpr ha.le)
            _ = 1 := inv_mul_cancel₀ ha.ne'
        calc rexp (ε * (l ^ 2 - y ^ 2)) * a⁻¹ * (f ⟨l, y⟩).norm
          = rexp (ε * (l ^ 2 - y ^ 2)) * (a⁻¹ * (f ⟨l, y⟩).norm) := by ring
          _ ≤ rexp (ε * Bmax) * 1 :=
            mul_le_mul h1 h2 (mul_nonneg (inv_nonneg.mpr ha.le) (C2.norm_nonneg _)) (rexp_pos _).le
          _ = rexp (ε * Bmax) := mul_one _
      · rw [hxu_eq, hlin_val u]
        have hθ : (u - l) / (u - l) = 1 := div_self (sub_pos.mpr hlu).ne'
        rw [hθ, sub_self, rpowa_zero_exp, rpowa_one_exp hb, one_mul]
        have h1 : rexp (ε * (u ^ 2 - y ^ 2)) ≤ rexp (ε * Bmax) :=
          rexp_strictMono.monotone (by rw [hxu_eq] at hx2; nlinarith [sq_nonneg y])
        have h2 : b⁻¹ * (f ⟨u, y⟩).norm ≤ 1 := by
          calc b⁻¹ * (f ⟨u, y⟩).norm ≤ b⁻¹ * b :=
            mul_le_mul_of_nonneg_left (hright y) (inv_nonneg.mpr hb.le)
            _ = 1 := inv_mul_cancel₀ hb.ne'
        calc rexp (ε * (u ^ 2 - y ^ 2)) * b⁻¹ * (f ⟨u, y⟩).norm
          = rexp (ε * (u ^ 2 - y ^ 2)) * (b⁻¹ * (f ⟨u, y⟩).norm) := by ring
          _ ≤ rexp (ε * Bmax) * 1 :=
            mul_le_mul h1 h2 (mul_nonneg (inv_nonneg.mpr hb.le) (C2.norm_nonneg _)) (rexp_pos _).le
          _ = rexp (ε * Bmax) := mul_one _
      · have hy2_eq : y ^ 2 = R ^ 2 := by rw [hy_bot]; ring
        have hsplit : rexp (ε * (x ^ 2 - y ^ 2)) = rexp (ε * x ^ 2) * rexp (-(ε * R ^ 2)) := by
          rw [hy2_eq, ← rexp_add]; congr 1; ring
        rw [hsplit]
        have hxB : rexp (ε * x ^ 2) ≤ rexp (ε * Bmax) :=
          rexp_strictMono.monotone (mul_le_mul_of_nonneg_left hx2 hε.le)
        have hmax_nn : 0 ≤ max a⁻¹ b⁻¹ := le_trans (inv_nonneg.mpr ha.le) (le_max_left _ _)
        calc rexp (ε * x ^ 2) * rexp (-(ε * R ^ 2)) * rexp (β + α * x) * (f ⟨x, y⟩).norm
          _ = rexp (ε * x ^ 2) *
              (rexp (-(ε * R ^ 2)) * (rexp (β + α * x) * (f ⟨x, y⟩).norm)) := by
              ring
          _ ≤ rexp (ε * Bmax) * (rexp (-(ε * R ^ 2)) * (max a⁻¹ b⁻¹ * M)) :=
              mul_le_mul hxB
                (mul_le_mul_of_nonneg_left (mul_le_mul (hlin_max x hxl hxu) (hstrip x y hxl hxu)
                  (C2.norm_nonneg _) hmax_nn) (rexp_pos _).le)
                (mul_nonneg (rexp_pos _).le (mul_nonneg (rexp_pos _).le (C2.norm_nonneg _)))
                (rexp_pos _).le
          _ ≤ rexp (ε * Bmax) * 1 := mul_le_mul_of_nonneg_left hR_bound (rexp_pos _).le
          _ = rexp (ε * Bmax) := mul_one _
      · have hy2_eq : y ^ 2 = R ^ 2 := by rw [hy_top]
        have hsplit : rexp (ε * (x ^ 2 - y ^ 2)) = rexp (ε * x ^ 2) * rexp (-(ε * R ^ 2)) := by
          rw [hy2_eq, ← rexp_add]; congr 1; ring
        rw [hsplit]
        have hxB : rexp (ε * x ^ 2) ≤ rexp (ε * Bmax) :=
          rexp_strictMono.monotone (mul_le_mul_of_nonneg_left hx2 hε.le)
        have hmax_nn : 0 ≤ max a⁻¹ b⁻¹ := le_trans (inv_nonneg.mpr ha.le) (le_max_left _ _)
        calc rexp (ε * x ^ 2) * rexp (-(ε * R ^ 2)) * rexp (β + α * x) * (f ⟨x, y⟩).norm
          _ = rexp (ε * x ^ 2) *
              (rexp (-(ε * R ^ 2)) * (rexp (β + α * x) * (f ⟨x, y⟩).norm)) := by
              ring
          _ ≤ rexp (ε * Bmax) * (rexp (-(ε * R ^ 2)) * (max a⁻¹ b⁻¹ * M)) :=
              mul_le_mul hxB
                (mul_le_mul_of_nonneg_left (mul_le_mul (hlin_max x hxl hxu) (hstrip x y hxl hxu)
                  (C2.norm_nonneg _) hmax_nn) (rexp_pos _).le)
                (mul_nonneg (rexp_pos _).le (mul_nonneg (rexp_pos _).le (C2.norm_nonneg _)))
                (rexp_pos _).le
          _ ≤ rexp (ε * Bmax) * 1 := mul_le_mul_of_nonneg_left hR_bound (rexp_pos _).le
          _ = rexp (ε * Bmax) := mul_one _
    have hfor_delta : ∀ δ : ℝ, 0 < δ → (h ⟨x₀, 0⟩).normSq ≤ rexp (ε * Bmax) ^ 2 + δ * Bmax := by
      intro δ hδ
      have hcont : Continuous (fun p : ℝ × ℝ => (h ⟨p.1, p.2⟩).normSq + δ * p.1 ^ 2) :=
        (continuous_exp_quad_sum I c ω ε α β).add (continuous_const.mul (continuous_fst.pow 2))
      let K : Set (ℝ × ℝ) := Set.Icc l u ×ˢ Set.Icc (-R) R
      have hK_ne : K.Nonempty := ⟨(x₀, 0), ⟨hx_l, hx_u⟩, ⟨by linarith, hR_pos.le⟩⟩
      obtain ⟨⟨xM, yM⟩, hmem, hmax⟩ :=
        (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hK_ne hcont.continuousOn
      rcases hmem with ⟨⟨hxM_l, hxM_u⟩, ⟨hyM_1, hyM_2⟩⟩
      have hon_bdry : xM = l ∨ xM = u ∨ yM = -R ∨ yM = R := by
        by_contra hint; push Not at hint
        rcases hint with ⟨h1, h2, h3, h4⟩
        obtain ⟨h₁, h₂, K_err, r₁, hKerr, hr₁, htaylor⟩ :=
          exp_quad_sum_local_quad I c ω hε α β ⟨xM, yM⟩
        exact no_interior_max_of_local_quad h hδ
          (lt_of_le_of_ne hxM_l (Ne.symm h1)) (lt_of_le_of_ne hxM_u h2)
          (lt_of_le_of_ne hyM_1 (Ne.symm h3)) (lt_of_le_of_ne hyM_2 h4)
          hmax hKerr hr₁ htaylor
      have hbd := hbdry xM yM hxM_l hxM_u hyM_1 hyM_2 hon_bdry
      have hbd_sq : (h ⟨xM, yM⟩).normSq ≤ rexp (ε * Bmax) ^ 2 := by
        rw [← C2.norm_sq]; exact pow_le_pow_left₀ (C2.norm_nonneg _) hbd 2
      have hmax0 := hmax (show (x₀, 0) ∈ K from ⟨⟨hx_l, hx_u⟩, ⟨by linarith, hR_pos.le⟩⟩)
      rw [Set.mem_ofPred_eq] at hmax0
      dsimp only at hmax0
      have hnn0 : 0 ≤ δ * x₀ ^ 2 := mul_nonneg hδ.le (sq_nonneg x₀)
      have hδx : δ * xM ^ 2 ≤ δ * Bmax := mul_le_mul_of_nonneg_left (hBmax_ge xM hxM_l hxM_u) hδ.le
      linarith
    have hh0_sq : (h ⟨x₀, 0⟩).normSq ≤ rexp (ε * Bmax) ^ 2 := by
      by_cases hB0 : Bmax = 0
      · have h1 := hfor_delta 1 zero_lt_one
        have hzero : (1 : ℝ) * Bmax = 0 := by rw [hB0, mul_zero]
        linarith
      · have hBpos : 0 < Bmax :=
          lt_of_le_of_ne (le_trans (sq_nonneg x₀) (hBmax_ge x₀ hx_l hx_u)) (Ne.symm hB0)
        refine le_of_forall_pos_le_add fun η hη => ?_
        have h1 := hfor_delta (η / Bmax) (div_pos hη hBpos)
        rwa [div_mul_cancel₀ _ hBpos.ne'] at h1
    have hh0_norm : (h ⟨x₀, 0⟩).norm ≤ rexp (ε * Bmax) := by
      have h1 := Real.sqrt_le_sqrt hh0_sq
      rwa [Real.sqrt_sq (rexp_pos _).le] at h1
    rw [hh_norm x₀ 0, hlin_val x₀] at hh0_norm
    simp only [zero_pow (by norm_num : 2 ≠ 0), sub_zero] at hh0_norm
    let Rval := rpowa a (1 - (x₀ - l) / (u - l)) * rpowa b ((x₀ - l) / (u - l))
    have hRval_pos : 0 < Rval := mul_pos (rpowa_pos _ _) (rpowa_pos _ _)
    have hmul :=
      mul_le_mul_of_nonneg_left hh0_norm (mul_pos (rexp_pos (-(ε * x₀ ^ 2))) hRval_pos).le
    have hcancel_l : rexp (-(ε * x₀ ^ 2)) * Rval * (rexp (ε * x₀ ^ 2) * Rval⁻¹ * (f ⟨x₀, 0⟩).norm) =
        (f ⟨x₀, 0⟩).norm := by
      have h1 : rexp (-(ε * x₀ ^ 2)) * rexp (ε * x₀ ^ 2) = 1 := by
        rw [← rexp_add, neg_add_cancel, rexp_zero]
      have h2 : Rval * Rval⁻¹ = 1 := mul_inv_cancel₀ hRval_pos.ne'
      calc rexp (-(ε * x₀ ^ 2)) * Rval * (rexp (ε * x₀ ^ 2) * Rval⁻¹ * (f ⟨x₀, 0⟩).norm)
        = (rexp (-(ε * x₀ ^ 2)) * rexp (ε * x₀ ^ 2)) * (Rval * Rval⁻¹) * (f ⟨x₀, 0⟩).norm := by ring
        _ = (f ⟨x₀, 0⟩).norm := by rw [h1, h2, one_mul, one_mul]
    have hcancel_r : rexp (-(ε * x₀ ^ 2)) * Rval * rexp (ε * Bmax) =
        rexp (ε * (Bmax - x₀ ^ 2)) * Rval := by
      have h1 : rexp (-(ε * x₀ ^ 2)) * rexp (ε * Bmax) = rexp (ε * (Bmax - x₀ ^ 2)) := by
        rw [← rexp_add]; congr 1; ring
      calc rexp (-(ε * x₀ ^ 2)) * Rval * rexp (ε * Bmax)
        = (rexp (-(ε * x₀ ^ 2)) * rexp (ε * Bmax)) * Rval := by ring
        _ = rexp (ε * (Bmax - x₀ ^ 2)) * Rval := by rw [h1]
    rw [hcancel_l, hcancel_r] at hmul
    exact hmul
  let Rval := rpowa a (1 - (x₀ - l) / (u - l)) * rpowa b ((x₀ - l) / (u - l))
  have hlim : Tendsto (fun n : ℕ => rexp ((1 / ((n : ℝ) + 1)) * (Bmax - x₀ ^ 2)) * Rval)
      atTop (nhds (rexp 0 * Rval)) := by
    have h1 :
      Tendsto (fun n : ℕ =>
      (1 / ((n : ℝ) + 1)) * (Bmax - x₀ ^ 2)) atTop (nhds (0 * (Bmax - x₀ ^ 2))) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (Bmax - x₀ ^ 2)
    rw [zero_mul] at h1
    exact (continuous_rexp.continuousAt.tendsto.comp h1).mul_const Rval
  rw [rexp_zero, one_mul] at hlim
  exact ge_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨0, fun n _ =>
    hfor_eps (1 / ((n : ℝ) + 1)) (by positivity)⟩)

/-! ## Section 6C: Finite-Block Mellin Operator and Hadamard `κ`-Growth Bound -/

/-- Hermitian inner product on `Fin m → Fin d → C2`. -/
def cVecInner {m d : ℕ} (u v : Fin m → Fin d → C2) : C2 :=
  ∑ a : Fin m, ∑ r : Fin d, (u a r).conj * v a r

/-- Squared Euclidean norm on `Fin m → Fin d → C2`. -/
def cVecNormSq {m d : ℕ} (u : Fin m → Fin d → C2) : ℝ :=
  ∑ a : Fin m, ∑ r : Fin d, (u a r).normSq

/-- Euclidean norm on `Fin m → Fin d → C2`. -/
noncomputable def cVecNorm {m d : ℕ} (u : Fin m → Fin d → C2) : ℝ :=
  Real.sqrt (cVecNormSq u)

lemma cVecNormSq_nonneg {m d : ℕ} (u : Fin m → Fin d → C2) : 0 ≤ cVecNormSq u :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => C2.normSq_nonneg _

lemma cVecNorm_nonneg {m d : ℕ} (u : Fin m → Fin d → C2) : 0 ≤ cVecNorm u :=
  Real.sqrt_nonneg _

lemma cVecNorm_sq {m d : ℕ} (u : Fin m → Fin d → C2) : (cVecNorm u) ^ 2 = cVecNormSq u :=
  Real.sq_sqrt (cVecNormSq_nonneg u)

/-- Cauchy-Schwarz inequality on `Fin m → Fin d → C2`. -/
lemma cVecInner_norm_le {m d : ℕ} (u v : Fin m → Fin d → C2) :
    (cVecInner u v).norm ≤ cVecNorm u * cVecNorm v := by
  have h1 : (cVecInner u v).norm ≤ ∑ p : Fin m × Fin d, (u p.1 p.2).norm * (v p.1 p.2).norm := by
    unfold cVecInner
    rw [Fintype.sum_prod_type]
    refine le_trans (C2.norm_sum_le _ _) (Finset.sum_le_sum fun a _ => ?_)
    refine le_trans (C2.norm_sum_le _ _) (Finset.sum_le_sum fun r _ => ?_)
    rw [C2.norm_mul, C2.norm_conj]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun p : Fin m × Fin d => (u p.1 p.2).norm) (fun p : Fin m × Fin d => (v p.1 p.2).norm)
  have hu : ∑ p : Fin m × Fin d, (u p.1 p.2).norm ^ 2 = cVecNormSq u := by
    rw [Fintype.sum_prod_type]; unfold cVecNormSq
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun r _ => C2.norm_sq _
  have hv : ∑ p : Fin m × Fin d, (v p.1 p.2).norm ^ 2 = cVecNormSq v := by
    rw [Fintype.sum_prod_type]; unfold cVecNormSq
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun r _ => C2.norm_sq _
  rw [hu, hv] at hcs
  have h2 : ∑ p : Fin m × Fin d, (u p.1 p.2).norm * (v p.1 p.2).norm ≤ cVecNorm u * cVecNorm v := by
    have hnn : 0 ≤ ∑ p : Fin m × Fin d, (u p.1 p.2).norm * (v p.1 p.2).norm :=
      Finset.sum_nonneg fun p _ => mul_nonneg (C2.norm_nonneg _) (C2.norm_nonneg _)
    have hsqrt := Real.sqrt_le_sqrt hcs
    rw [Real.sqrt_sq hnn, Real.sqrt_mul (cVecNormSq_nonneg u)] at hsqrt
    exact hsqrt
  exact le_trans h1 h2

lemma cVecNorm_add_le {m d : ℕ} (u v : Fin m → Fin d → C2) :
    cVecNorm (fun a r => u a r + v a r) ≤ cVecNorm u + cVecNorm v := by
  have hsum_cross : ∑ p : Fin m × Fin d, (u p.1 p.2).norm * (v p.1 p.2).norm ≤
      cVecNorm u * cVecNorm v := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun p : Fin m × Fin d => (u p.1 p.2).norm) (fun p : Fin m × Fin d => (v p.1 p.2).norm)
    have hu : ∑ p : Fin m × Fin d, (u p.1 p.2).norm ^ 2 = cVecNormSq u := by
      rw [Fintype.sum_prod_type]; unfold cVecNormSq
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun r _ => C2.norm_sq _
    have hv : ∑ p : Fin m × Fin d, (v p.1 p.2).norm ^ 2 = cVecNormSq v := by
      rw [Fintype.sum_prod_type]; unfold cVecNormSq
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun r _ => C2.norm_sq _
    rw [hu, hv] at hcs
    have hnn : 0 ≤ ∑ p : Fin m × Fin d, (u p.1 p.2).norm * (v p.1 p.2).norm :=
      Finset.sum_nonneg fun p _ => mul_nonneg (C2.norm_nonneg _) (C2.norm_nonneg _)
    have hsqrt := Real.sqrt_le_sqrt hcs
    rwa [Real.sqrt_sq hnn, Real.sqrt_mul (cVecNormSq_nonneg u)] at hsqrt
  have hsq : cVecNormSq (fun a r => u a r + v a r) ≤ (cVecNorm u + cVecNorm v) ^ 2 := by
    have hpt : ∀ a r, (u a r + v a r).normSq ≤
        (u a r).normSq + (v a r).normSq + 2 * ((u a r).norm * (v a r).norm) := by
      intro a r
      have h1 := pow_le_pow_left₀ (C2.norm_nonneg _) (C2.norm_add_le (u a r) (v a r)) 2
      rw [C2.norm_sq, add_sq, C2.norm_sq, C2.norm_sq] at h1
      linarith
    have hsum1 : cVecNormSq (fun a r => u a r + v a r) ≤
        cVecNormSq u + cVecNormSq v + 2 * ∑ p : Fin m × Fin d,
          (u p.1 p.2).norm * (v p.1 p.2).norm := by
      unfold cVecNormSq
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun r _ => hpt a r
    rw [add_sq, cVecNorm_sq, cVecNorm_sq]
    linarith
  calc cVecNorm (fun a r => u a r + v a r)
    ≤ Real.sqrt ((cVecNorm u + cVecNorm v) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = cVecNorm u + cVecNorm v := Real.sqrt_sq (add_nonneg (cVecNorm_nonneg u) (cVecNorm_nonneg v))

lemma cVecNorm_sub_ge {m d : ℕ} (u v : Fin m → Fin d → C2) :
    cVecNorm u - cVecNorm v ≤ cVecNorm (fun a r => u a r - v a r) := by
  have h := cVecNorm_add_le (fun a r => u a r - v a r) v
  have heq : (fun a r => u a r - v a r + v a r) = u := by
    funext a r; exact sub_add_cancel _ _
  rw [heq] at h
  linarith

lemma cVecNorm_real_mul {m d : ℕ} (c : ℝ) (v : Fin m → Fin d → C2) :
    cVecNorm (fun a r => C2.ofReal c * v a r) = |c| * cVecNorm v := by
  have hsq : cVecNormSq (fun a r => C2.ofReal c * v a r) = c ^ 2 * cVecNormSq v := by
    unfold cVecNormSq
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [C2.normSq_mul]
    simp [C2.normSq, C2.ofReal]
  unfold cVecNorm
  rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Time index `t_a = k₀ + a + 1 ≥ 1` on the finite block `[k₀, k₀ + m)`. -/
def tVal (k₀ a : ℕ) : ℝ := ((k₀ + a + 1 : ℕ) : ℝ)

lemma tVal_pos (k₀ a : ℕ) : 0 < tVal k₀ a := by
  unfold tVal; positivity

/-- Finite-block Mellin operator `S_λ(s)` on `Fin m → Fin d → C2`:
`(S_λ(s) v)_a = ∑_{b < a} (t_b / t_a)^s K_λ(k₀ + a, k₀ + b) v_b`. -/
noncomputable def SOp {d : ℕ} (alg : NonAdaptiveAlgorithm d) (lam : ℝ)
    (k₀ m : ℕ) (s : C2) (v : Fin m → Fin d → C2) : Fin m → Fin d → C2 :=
  fun a i =>
    ∑ b : Fin m,
      if b.val < a.val then
        cpowa (tVal k₀ b.val / tVal k₀ a.val) s *
          ∑ r : Fin d, C2.ofReal (KMat alg lam (k₀ + a.val) (k₀ + b.val) i r) * v b r
      else 0

/-- Exact finite-block inverse identity from `K_mat_resolvent_kappa`:
for `w = v + (κ - 1) S_μ(s) v`, we have `w - (1 - 1/κ) S_L(s) w = v` identically! -/
lemma S_op_inverse_identity {d : ℕ} (alg : NonAdaptiveAlgorithm d) {μ L : ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (k₀ m : ℕ) (s : C2) (v : Fin m → Fin d → C2) :
    let κ : ℝ := L / μ
    let w : Fin m → Fin d → C2 := fun a i => v a i + C2.ofReal (κ - 1) * SOp alg μ k₀ m s v a i
    ∀ a i, w a i - C2.ofReal (1 - 1 / κ) * SOp alg L k₀ m s w a i = v a i := by
  intro κ w a i
  have hκ_pos : 0 < κ := div_pos hL hμ
  -- First prove `S_L (v + (κ - 1) S_μ v) = S_L v + (κ - 1) S_L (S_μ v)`
  have hlin : SOp alg L k₀ m s w a i =
      SOp alg L k₀ m s v a i + C2.ofReal (κ - 1) * SOp alg L k₀ m s (SOp alg μ k₀ m s v) a i :=
        by
    conv_lhs => rw [SOp]
    conv_rhs =>
      arg 1; rw [SOp]
    conv_rhs =>
      arg 2; arg 2; rw [SOp]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hba : b.val < a.val
    · simp only [hba, ↓reduceIte, w]
      have hinner : ∑ r : Fin d, C2.ofReal (KMat alg L (k₀ + a.val) (k₀ + b.val) i r) *
            (v b r + C2.ofReal (κ - 1) * SOp alg μ k₀ m s v b r) =
          (∑ r : Fin d, C2.ofReal (KMat alg L (k₀ + a.val) (k₀ + b.val) i r) * v b r) +
          C2.ofReal (κ - 1) *
            ∑ r : Fin d,
              C2.ofReal (KMat alg L (k₀ + a.val) (k₀ + b.val) i r) * SOp alg μ k₀ m s v b r := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => by ring
      rw [hinner]; ring
    · simp only [hba, ↓reduceIte, mul_zero, add_zero]
  -- Compute `S_L (S_μ v) a i` using `cpowa_mul_base` and block restriction of `K_L * K_μ`
  have hcomp : SOp alg L k₀ m s (SOp alg μ k₀ m s v) a i =
      ∑ b : Fin m, if b.val < a.val then
        cpowa (tVal k₀ b.val / tVal k₀ a.val) s *
          ∑ r : Fin d, C2.ofReal ((∑ n ∈ Finset.range (k₀ + a.val),
            KMat alg L (k₀ + a.val) n * KMat alg μ n (k₀ + b.val)) i r) * v b r
      else 0 := by
    unfold SOp
    -- Expand double sum over `c < a` and `b < c`
    have hstep1 : ∀ c : Fin m,
        (if c.val < a.val then cpowa (tVal k₀ c.val / tVal k₀ a.val) s *
          ∑ p : Fin d, C2.ofReal (KMat alg L (k₀ + a.val) (k₀ + c.val) i p) *
            ∑ b : Fin m, if b.val < c.val then cpowa (tVal k₀ b.val / tVal k₀ c.val) s *
              ∑ r : Fin d,
                C2.ofReal (KMat alg μ (k₀ + c.val) (k₀ + b.val) p r) * v b r else 0 else 0) =
        ∑ b : Fin m, if b.val < a.val then
          cpowa (tVal k₀ b.val / tVal k₀ a.val) s *
            ∑ r : Fin d, (if c.val < a.val ∧ b.val < c.val then
              C2.ofReal ((KMat alg L (k₀ + a.val) (k₀ + c.val) *
                KMat alg μ (k₀ + c.val) (k₀ + b.val)) i r)
            else 0) * v b r
        else 0 := by
      intro c
      by_cases hca : c.val < a.val
      · simp only [hca, true_and, ↓reduceIte]
        -- Push `p` sum inside `b` sum
        have hswap_p : ∑ p : Fin d, C2.ofReal (KMat alg L (k₀ + a.val) (k₀ + c.val) i p) *
              ∑ b : Fin m, (if b.val < c.val then cpowa (tVal k₀ b.val / tVal k₀ c.val) s *
                ∑ r : Fin d, C2.ofReal (KMat alg μ (k₀ + c.val) (k₀ + b.val) p r) * v b r else 0) =
            ∑ b : Fin m, if b.val < c.val then cpowa (tVal k₀ b.val / tVal k₀ c.val) s *
              ∑ r : Fin d, C2.ofReal ((KMat alg L (k₀ + a.val) (k₀ + c.val) *
                KMat alg μ (k₀ + c.val) (k₀ + b.val)) i r) * v b r else 0 := by
          have hdist_b : ∀ p : Fin d,
              C2.ofReal (KMat alg L (k₀ + a.val) (k₀ + c.val) i p) *
                ∑ b : Fin m, (if b.val < c.val then cpowa (tVal k₀ b.val / tVal k₀ c.val) s *
                  ∑ r : Fin d,
                    C2.ofReal (KMat alg μ (k₀ + c.val) (k₀ + b.val) p r) * v b r else 0) =
              ∑ b : Fin m, C2.ofReal (KMat alg L (k₀ + a.val) (k₀ + c.val) i p) *
                (if b.val < c.val then cpowa (tVal k₀ b.val / tVal k₀ c.val) s *
                  ∑ r : Fin d,
                    C2.ofReal (KMat alg μ (k₀ + c.val) (k₀ + b.val) p r) * v b r else 0) :=
            fun p => Finset.mul_sum _ _ _
          simp_rw [hdist_b]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hbc : b.val < c.val
          · simp only [hbc, ↓reduceIte]
            have hpull : ∑ p : Fin d, C2.ofReal (KMat alg L (k₀ + a.val) (k₀ + c.val) i p) *
                  (cpowa (tVal k₀ b.val / tVal k₀ c.val) s *
                    ∑ r : Fin d, C2.ofReal (KMat alg μ (k₀ + c.val) (k₀ + b.val) p r) * v b r) =
                cpowa (tVal k₀ b.val / tVal k₀ c.val) s *
                  ∑ r : Fin d, (∑ p : Fin d, C2.ofReal (KMat alg L (k₀ + a.val) (k₀ + c.val) i p) *
                    C2.ofReal (KMat alg μ (k₀ + c.val) (k₀ + b.val) p r)) * v b r := by
              rw [Finset.mul_sum]
              have hleft : ∀ p : Fin d,
                  C2.ofReal (KMat alg L (k₀ + a.val) (k₀ + c.val) i p) *
                    (cpowa (tVal k₀ b.val / tVal k₀ c.val) s *
                      ∑ r : Fin d, C2.ofReal (KMat alg μ (k₀ + c.val) (k₀ + b.val) p r) * v b r) =
                  ∑ r : Fin d, cpowa (tVal k₀ b.val / tVal k₀ c.val) s *
                    ((C2.ofReal (KMat alg L (k₀ + a.val) (k₀ + c.val) i p) *
                      C2.ofReal (KMat alg μ (k₀ + c.val) (k₀ + b.val) p r)) * v b r) := by
                intro p; rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun r _ => by ring
              simp_rw [hleft]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]
            rw [hpull]
            congr 1
            refine Finset.sum_congr rfl fun r _ => ?_
            congr 1
            rw [Matrix.mul_apply]
            have hsum_real : ∀ (f : Fin d → ℝ), C2.ofReal (∑ p : Fin d, f p) = ∑ p : Fin d,
              C2.ofReal (f p) := by
              intro f; ext
              · simp [C2.sum_re]
              · simp [C2.sum_im]
            rw [hsum_real]
            refine Finset.sum_congr rfl fun p _ => (C2.ofReal_mul _ _).symm
          · simp only [hbc, ↓reduceIte, mul_zero, Finset.sum_const_zero]
        rw [hswap_p, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hbc : b.val < c.val
        · have hba : b.val < a.val := lt_trans hbc hca
          simp only [hbc, hba, ↓reduceIte]
          rw [← mul_assoc, ← cpowa_mul_base (div_pos (tVal_pos k₀ c.val) (tVal_pos k₀ a.val))
            (div_pos (tVal_pos k₀ b.val) (tVal_pos k₀ c.val))]
          have hfrac : (tVal k₀ c.val / tVal k₀ a.val) * (tVal k₀ b.val / tVal k₀ c.val) =
              tVal k₀ b.val / tVal k₀ a.val := by
            field_simp [(tVal_pos k₀ c.val).ne']
          rw [hfrac]
        · by_cases hba : b.val < a.val <;> simp [hbc, hba]
      · simp only [hca, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero, mul_zero, ite_self]
    simp_rw [hstep1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hba : b.val < a.val
    · simp only [hba, ↓reduceIte]
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_mul]
      congr 1
      have hsum_real : ∀ (f : Fin m → ℝ),
          ∑ c : Fin m, (if c.val < a.val ∧ b.val < c.val then C2.ofReal (f c) else 0) =
          C2.ofReal (∑ c : Fin m, if c.val < a.val ∧ b.val < c.val then f c else 0) := by
        intro f; ext
        · simp only [C2.sum_re, C2.ofReal_re]
          refine Finset.sum_congr rfl fun c _ => by split_ifs <;> rfl
        · simp only [C2.sum_im, C2.ofReal_im]
          exact Finset.sum_eq_zero fun c _ => by split_ifs <;> rfl
      rw [hsum_real]
      congr 1
      -- Show `∑ c : Fin m, if c < a ∧ b < c then (K_L * K_μ) i r else 0 = (∑ n < k₀ + a, K_L *
      -- K_μ) i r`
      rw [Matrix.sum_apply, ← Finset.sum_filter]
      have hfilt_rhs : ∑ n ∈ Finset.range (k₀ + a.val),
            (KMat alg L (k₀ + a.val) n * KMat alg μ n (k₀ + b.val)) i r =
          ∑ n ∈ (Finset.range (k₀ + a.val)).filter (fun n => k₀ + b.val < n),
            (KMat alg L (k₀ + a.val) n * KMat alg μ n (k₀ + b.val)) i r := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnot => ?_
        have hle : n ≤ k₀ + b.val := by
          simp only [Finset.mem_filter, hn, true_and, not_lt] at hnot; exact hnot
        rw [K_mat_eq_zero_of_le alg μ hle, Matrix.mul_zero, Matrix.zero_apply]
      rw [hfilt_rhs]
      refine Finset.sum_bij (fun (c : Fin m) _ => k₀ + c.val) ?_ ?_ ?_ ?_
      · intro c hc
        have hcb := (Finset.mem_filter.mp hc).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
      · intro c₁ _ c₂ _ h
        exact Fin.ext (by omega)
      · intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hn1, hn2⟩
        have hlt : n < k₀ + a.val := Finset.mem_range.mp hn1
        refine ⟨⟨n - k₀, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, ?_⟩
        dsimp only; omega
      · intro c _; rfl
    · simp [hba]
  -- Substitute `hlin` and `hcomp`, and apply `K_mat_resolvent_kappa`!
  rw [hlin, hcomp]
  have hcombine : C2.ofReal (κ - 1) * SOp alg μ k₀ m s v a i -
      C2.ofReal (1 - 1 / κ) * (SOp alg L k₀ m s v a i +
        C2.ofReal (κ - 1) * ∑ b : Fin m, if b.val < a.val then
          cpowa (tVal k₀ b.val / tVal k₀ a.val) s *
            ∑ r : Fin d, C2.ofReal ((∑ n ∈ Finset.range (k₀ + a.val),
              KMat alg L (k₀ + a.val) n * KMat alg μ n (k₀ + b.val)) i r) * v b r else 0) = 0 :=
                by
    unfold SOp
    have hfactor : ∀ (c₁ c₂ c₃ : ℝ) (x y z : C2),
        C2.ofReal c₁ * x - C2.ofReal c₂ * (y + C2.ofReal c₃ * z) =
        C2.ofReal c₁ * x - C2.ofReal c₂ * y - C2.ofReal (c₂ * c₃) * z := by
      intro c₁ c₂ c₃ x y z; rw [C2.ofReal_mul]; ring
    rw [hfactor, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hba : b.val < a.val
    · simp only [hba, ↓reduceIte]
      have hcoeff_sum :
          C2.ofReal (κ - 1) * (cpowa (tVal k₀ b.val / tVal k₀ a.val) s *
            ∑ r : Fin d, C2.ofReal (KMat alg μ (k₀ + a.val) (k₀ + b.val) i r) * v b r) -
          C2.ofReal (1 - 1 / κ) * (cpowa (tVal k₀ b.val / tVal k₀ a.val) s *
            ∑ r : Fin d, C2.ofReal (KMat alg L (k₀ + a.val) (k₀ + b.val) i r) * v b r) -
          C2.ofReal ((1 - 1 / κ) * (κ - 1)) * (cpowa (tVal k₀ b.val / tVal k₀ a.val) s *
            ∑ r : Fin d, C2.ofReal ((∑ n ∈ Finset.range (k₀ + a.val),
              KMat alg L (k₀ + a.val) n * KMat alg μ n (k₀ + b.val)) i r) * v b r) =
          cpowa (tVal k₀ b.val / tVal k₀ a.val) s *
            ∑ r : Fin d, C2.ofReal ((κ - 1) * KMat alg μ (k₀ + a.val) (k₀ + b.val) i r -
              (1 - 1 / κ) * KMat alg L (k₀ + a.val) (k₀ + b.val) i r -
              ((1 - 1 / κ) * (κ - 1)) * (∑ n ∈ Finset.range (k₀ + a.val),
                KMat alg L (k₀ + a.val) n * KMat alg μ n (k₀ + b.val)) i r) * v b r := by
        simp_rw [← mul_assoc, Finset.mul_sum]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hsub1 : ∀ x y : ℝ, C2.ofReal (x - y) = C2.ofReal x - C2.ofReal y := by
          intro x y; ext <;> simp [C2.ofReal]
        simp only [hsub1, C2.ofReal_mul]
        ring
      rw [hcoeff_sum]
      have hzero_r : ∀ r : Fin d,
          (κ - 1) * KMat alg μ (k₀ + a.val) (k₀ + b.val) i r -
          (1 - 1 / κ) * KMat alg L (k₀ + a.val) (k₀ + b.val) i r -
          ((1 - 1 / κ) * (κ - 1)) * (∑ n ∈ Finset.range (k₀ + a.val),
            KMat alg L (k₀ + a.val) n * KMat alg μ n (k₀ + b.val)) i r = 0 := by
        intro r
        have hres :=
          congrFun (congrFun (K_mat_resolvent_kappa alg hμ hL (k₀ + a.val) (k₀ + b.val)).1 i) r
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hres
        have h1 : κ - 1 = (1 - 1 / κ) * κ := by field_simp [hκ_pos.ne']
        rw [h1] at hres ⊢
        linear_combination (1 - 1 / κ) * hres
      have hsum0 : ∑ r : Fin d, C2.ofReal ((κ - 1) * KMat alg μ (k₀ + a.val) (k₀ + b.val) i r -
            (1 - 1 / κ) * KMat alg L (k₀ + a.val) (k₀ + b.val) i r -
            ((1 - 1 / κ) * (κ - 1)) * (∑ n ∈ Finset.range (k₀ + a.val),
              KMat alg L (k₀ + a.val) n * KMat alg μ n (k₀ + b.val)) i r) * v b r = 0 := by
        refine Finset.sum_eq_zero fun r _ => ?_
        rw [hzero_r r]
        have h0 : C2.ofReal 0 = 0 := by ext <;> simp [C2.ofReal]
        rw [h0, zero_mul]
      rw [hsum0, mul_zero]
    · simp [hba]
  dsimp only [w]
  calc
    v a i + C2.ofReal (κ - 1) * SOp alg μ k₀ m s v a i -
        C2.ofReal (1 - 1 / κ) * (SOp alg L k₀ m s v a i +
          C2.ofReal (κ - 1) * ∑ b : Fin m, if b.val < a.val then
            cpowa (tVal k₀ b.val / tVal k₀ a.val) s *
              ∑ r : Fin d, C2.ofReal ((∑ n ∈ Finset.range (k₀ + a.val),
                KMat alg L (k₀ + a.val) n * KMat alg μ n (k₀ + b.val)) i r) * v b r else 0)
      = v a i + (C2.ofReal (κ - 1) * SOp alg μ k₀ m s v a i -
          C2.ofReal (1 - 1 / κ) * (SOp alg L k₀ m s v a i +
            C2.ofReal (κ - 1) * ∑ b : Fin m, if b.val < a.val then
              cpowa (tVal k₀ b.val / tVal k₀ a.val) s *
                ∑ r : Fin d, C2.ofReal ((∑ n ∈ Finset.range (k₀ + a.val),
                  KMat alg L (k₀ + a.val) n * KMat alg μ n (k₀ + b.val)) i r) * v b r else 0)) :=
                    by
                    ring
    _ = v a i + 0 := by rw [hcombine]
    _ = v a i := add_zero _

/-- Uniform operator-norm bound for the Mellin operator `S_λ(s)` on `Re(s) > 0`:
`‖S_λ(s) v‖² ≤ (V * d / (2 * Re(s))) * ‖v‖²`. -/
lemma S_op_normSq_le {d : ℕ} (alg : NonAdaptiveAlgorithm d) {lam V : ℝ}
    (hV : 0 ≤ V) (k₀ m : ℕ) {s : C2} (hs : 0 < s.re)
    (hv : ∀ k ≥ k₀, ∑ j ∈ Finset.range k, frobSq (KMat alg lam k j) ≤ V * (d : ℝ) / ((k : ℝ) + 1))
    (v : Fin m → Fin d → C2) :
    cVecNormSq (SOp alg lam k₀ m s v) ≤ (V * (d : ℝ) / (2 * s.re)) * cVecNormSq v := by
  let σ : ℝ := s.re
  -- Step 1: for each `(a, i)`, apply Cauchy-Schwarz over `(b, r)` with `b < a`
  have hrow_a : ∀ a : Fin m,
      ∑ i : Fin d, (SOp alg lam k₀ m s v a i).normSq ≤
        (V * (d : ℝ) / tVal k₀ a.val) *
          ∑ b : Fin m, if b.val < a.val then
            rpowa (tVal k₀ b.val / tVal k₀ a.val) (2 * σ) * ∑ r : Fin d, (v b r).normSq
          else 0 := by
    intro a
    have hpt_i : ∀ i : Fin d,
        (SOp alg lam k₀ m s v a i).normSq ≤
          (∑ b : Fin m, if b.val < a.val then ∑ r : Fin d,
            (KMat alg lam (k₀ + a.val) (k₀ + b.val) i r) ^ 2 else 0) *
          (∑ b : Fin m, if b.val < a.val then
            rpowa (tVal k₀ b.val / tVal k₀ a.val) (2 * σ) * ∑ r : Fin d, (v b r).normSq else 0) :=
              by
      intro i
      let A : Fin m × Fin d → ℝ := fun p =>
        if p.1.val < a.val then |KMat alg lam (k₀ + a.val) (k₀ + p.1.val) i p.2| else 0
      let B : Fin m × Fin d → ℝ := fun p =>
        if p.1.val < a.val then rpowa (tVal k₀ p.1.val / tVal k₀ a.val) σ * (v p.1 p.2).norm else 0
      have htri : (SOp alg lam k₀ m s v a i).norm ≤ ∑ p : Fin m × Fin d, A p * B p := by
        unfold SOp
        rw [Fintype.sum_prod_type]
        refine le_trans (C2.norm_sum_le _ _) (Finset.sum_le_sum fun b _ => ?_)
        by_cases hba : b.val < a.val
        · simp only [hba, ↓reduceIte, A, B]
          rw [C2.norm_mul, cNorm_cpowa]
          refine le_trans (mul_le_mul_of_nonneg_left (C2.norm_sum_le _ _) (rpowa_pos _ _).le) ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun r _ => ?_
          rw [C2.norm_mul, C2.norm_ofReal]
          exact le_of_eq (by ring)
        · simp only [hba, ↓reduceIte, C2.norm_zero, A, B, mul_zero, Finset.sum_const_zero, le_rfl]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ A B
      have hsqA : ∑ p : Fin m × Fin d, (A p) ^ 2 =
          ∑ b : Fin m, if b.val < a.val then ∑ r : Fin d,
            (KMat alg lam (k₀ + a.val) (k₀ + b.val) i r) ^ 2 else 0 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hba : b.val < a.val
        · simp only [hba, ↓reduceIte, A, sq_abs]
        · simp only [hba, ↓reduceIte, A, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero]
      have hsqB : ∑ p : Fin m × Fin d, (B p) ^ 2 =
          ∑ b : Fin m, if b.val < a.val then
            rpowa (tVal k₀ b.val / tVal k₀ a.val) (2 * σ) * ∑ r : Fin d, (v b r).normSq else 0 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hba : b.val < a.val
        · simp only [hba, ↓reduceIte, B, mul_pow, C2.norm_sq]
          rw [← Finset.mul_sum]
          congr 1
          rw [sq, ← rpowa_add, show σ + σ = 2 * σ by ring]
        · simp only [hba, ↓reduceIte, B, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero]
      rw [← C2.norm_sq]
      calc (SOp alg lam k₀ m s v a i).norm ^ 2
        ≤ (∑ p : Fin m × Fin d, A p * B p) ^ 2 := pow_le_pow_left₀ (C2.norm_nonneg _) htri 2
        _ ≤ (∑ p : Fin m × Fin d, (A p) ^ 2) * ∑ p : Fin m × Fin d, (B p) ^ 2 := hcs
        _ = _ := by rw [hsqA, hsqB]
    have hsum_i := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt_i i
    rw [← Finset.sum_mul] at hsum_i
    have hfrob_eq : ∑ i : Fin d, ∑ b : Fin m,
          (if b.val < a.val then ∑ r : Fin d,
            (KMat alg lam (k₀ + a.val) (k₀ + b.val) i r) ^ 2 else 0) =
        ∑ b : Fin m,
          if b.val < a.val then frobSq (KMat alg lam (k₀ + a.val) (k₀ + b.val)) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hba : b.val < a.val
      · simp only [hba, ↓reduceIte]; rfl
      · simp [hba]
    have hfrob_le : ∑ b : Fin m,
      (if b.val < a.val then frobSq (KMat alg lam (k₀ + a.val) (k₀ + b.val)) else 0) ≤
        V * (d : ℝ) / tVal k₀ a.val := by
      rw [← Finset.sum_filter]
      have hsub : ∑ b ∈ Finset.univ.filter (fun b : Fin m => b.val < a.val),
            frobSq (KMat alg lam (k₀ + a.val) (k₀ + b.val)) ≤
          ∑ j ∈ Finset.range (k₀ + a.val), frobSq (KMat alg lam (k₀ + a.val) j) := by
        let g : Fin m → ℕ := fun b => k₀ + b.val
        have hinj : ∀ b₁ ∈ Finset.univ.filter (fun b : Fin m => b.val < a.val),
            ∀ b₂ ∈ Finset.univ.filter (fun b : Fin m => b.val < a.val), g b₁ = g b₂ → b₁ = b₂ := by
          intro b₁ _ b₂ _ h; dsimp only [g] at h; exact Fin.ext (by omega)
        have hmaps :
          (Finset.univ.filter (fun b : Fin m => b.val < a.val)).image g ⊆ Finset.range (k₀ +
            a.val) := by
          rw [Finset.image_subset_iff]
          intro b hb; have hba := (Finset.mem_filter.mp hb).2
          exact Finset.mem_range.mpr (by dsimp only [g]; omega)
        have himg : ∑ b ∈ Finset.univ.filter (fun b : Fin m => b.val < a.val),
              frobSq (KMat alg lam (k₀ + a.val) (k₀ + b.val)) =
            ∑ j ∈ (Finset.univ.filter (fun b : Fin m => b.val < a.val)).image g,
              frobSq (KMat alg lam (k₀ + a.val) j) := by
          rw [Finset.sum_image (fun b₁ hb₁ b₂ hb₂ h => hinj b₁ hb₁ b₂ hb₂ h)]
        rw [himg]
        exact Finset.sum_le_sum_of_subset_of_nonneg hmaps (fun _ _ _ => frobSq_nonneg _)
      have hvk := hv (k₀ + a.val) (Nat.le_add_right k₀ a.val)
      have ht_eq : ((k₀ + a.val : ℕ) : ℝ) + 1 = tVal k₀ a.val := by unfold tVal; push_cast; ring
      rw [ht_eq] at hvk
      exact le_trans hsub hvk
    have hB_nn : 0 ≤ ∑ b : Fin m, if b.val < a.val then
        rpowa (tVal k₀ b.val / tVal k₀ a.val) (2 * σ) * ∑ r : Fin d, (v b r).normSq else 0 := by
      refine Finset.sum_nonneg fun b _ => ?_
      split_ifs
      · exact mul_nonneg (rpowa_pos _ _).le (Finset.sum_nonneg fun _ _ => C2.normSq_nonneg _)
      · exact le_rfl
    rw [hfrob_eq] at hsum_i
    exact le_trans hsum_i (mul_le_mul_of_nonneg_right hfrob_le hB_nn)
  -- Step 2: sum over `a : Fin m`, swap sums `a ↔ b`, apply `sum_Ico_rpowa_le`!
  unfold cVecNormSq
  refine le_trans (Finset.sum_le_sum fun a _ => hrow_a a) ?_
  have hswap : ∑ a : Fin m, (V * (d : ℝ) / tVal k₀ a.val) *
        (∑ b : Fin m, if b.val < a.val then
          rpowa (tVal k₀ b.val / tVal k₀ a.val) (2 * σ) * ∑ r : Fin d, (v b r).normSq else 0) =
      V * (d : ℝ) * ∑ b : Fin m, (∑ r : Fin d, (v b r).normSq) *
        (rpowa (tVal k₀ b.val) (2 * σ) *
          ∑ a : Fin m, if b.val < a.val then rpowa (tVal k₀ a.val) (-1 - 2 * σ) else 0) := by
    have hsplit_pow : ∀ (a b : Fin m),
        (1 / tVal k₀ a.val) * rpowa (tVal k₀ b.val / tVal k₀ a.val) (2 * σ) =
          rpowa (tVal k₀ b.val) (2 * σ) * rpowa (tVal k₀ a.val) (-1 - 2 * σ) := by
      intro a b
      have hta := tVal_pos k₀ a.val
      have htb := tVal_pos k₀ b.val
      unfold rpowa
      rw [rlog_div htb hta, ← rexp_add]
      have hinv : 1 / tVal k₀ a.val = rexp (-rlog (tVal k₀ a.val)) := by
        rw [rexp_neg, rexp_rlog hta, one_div]
      rw [hinv, ← rexp_add]
      congr 1; ring
    have hpull : ∀ a : Fin m,
        (V * (d : ℝ) / tVal k₀ a.val) *
          (∑ b : Fin m, if b.val < a.val then
            rpowa (tVal k₀ b.val / tVal k₀ a.val) (2 * σ) * ∑ r : Fin d, (v b r).normSq else 0) =
        V * (d : ℝ) * ∑ b : Fin m, if b.val < a.val then
          (∑ r : Fin d, (v b r).normSq) *
            (rpowa (tVal k₀ b.val) (2 * σ) * rpowa (tVal k₀ a.val) (-1 - 2 * σ)) else 0 := by
      intro a
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hba : b.val < a.val
      · simp only [hba, ↓reduceIte]
        have hsp := hsplit_pow a b
        calc V * (d : ℝ) / tVal k₀ a.val *
          (rpowa (tVal k₀ b.val / tVal k₀ a.val) (2 * σ) * ∑ r : Fin d, (v b r).normSq)
          = V * (d : ℝ) * ((∑ r : Fin d, (v b r).normSq) *
              ((1 / tVal k₀ a.val) * rpowa (tVal k₀ b.val / tVal k₀ a.val) (2 * σ))) := by ring
          _ = V * (d : ℝ) * ((∑ r : Fin d, (v b r).normSq) *
              (rpowa (tVal k₀ b.val) (2 * σ) * rpowa (tVal k₀ a.val) (-1 - 2 * σ))) := by rw [hsp]
      · simp [hba]
    simp_rw [hpull]
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hba : b.val < a.val <;> simp [hba]
  rw [hswap]
  have htele_b : ∀ b : Fin m,
      rpowa (tVal k₀ b.val) (2 * σ) *
        (∑ a : Fin m, if b.val < a.val then rpowa (tVal k₀ a.val) (-1 - 2 * σ) else 0) ≤
          1 / (2 * σ) := by
    intro b
    let n₀ : ℕ := k₀ + b.val + 1
    have hn₀ : 1 ≤ n₀ := by omega
    have hsum_eq : ∑ a : Fin m, (if b.val < a.val then rpowa (tVal k₀ a.val) (-1 - 2 * σ) else 0) =
        ∑ n ∈ Finset.Ico (n₀ + 1) (k₀ + m + 1), rpowa (n : ℝ) (-1 - 2 * σ) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun (a : Fin m) _ => k₀ + a.val + 1) ?_ ?_ ?_ ?_
      · intro a ha
        have hba := (Finset.mem_filter.mp ha).2
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro a₁ _ a₂ _ h; exact Fin.ext (by omega)
      · intro n hn
        rcases Finset.mem_Ico.mp hn with ⟨h1, h2⟩
        refine ⟨⟨n - k₀ - 1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, ?_⟩
        dsimp only; omega
      · intro a _; rfl
    rw [hsum_eq]
    have hbound := sum_Ico_rpowa_le hn₀ hs (k₀ + m + 1)
    have hcancel : rpowa (n₀ : ℝ) (2 * σ) * (rpowa (n₀ : ℝ) (-2 * σ) / (2 * σ)) = 1 / (2 * σ) := by
      have h1 : rpowa (n₀ : ℝ) (2 * σ) * rpowa (n₀ : ℝ) (-2 * σ) = 1 := by
        rw [← rpowa_add, show 2 * σ + -2 * σ = 0 by ring, rpowa_zero_exp]
      calc rpowa (n₀ : ℝ) (2 * σ) * (rpowa (n₀ : ℝ) (-2 * σ) / (2 * σ))
        = (rpowa (n₀ : ℝ) (2 * σ) * rpowa (n₀ : ℝ) (-2 * σ)) / (2 * σ) := by ring
        _ = 1 / (2 * σ) := by rw [h1]
    have ht_n0 : tVal k₀ b.val = (n₀ : ℝ) := rfl
    rw [ht_n0]
    calc rpowa (n₀ : ℝ) (2 * σ) * ∑ n ∈ Finset.Ico (n₀ + 1) (k₀ + m + 1), rpowa (n : ℝ) (-1 - 2 * σ)
      ≤ rpowa (n₀ : ℝ) (2 * σ) * (rpowa (n₀ : ℝ) (-2 * σ) / (2 * σ)) :=
          mul_le_mul_of_nonneg_left hbound (rpowa_pos _ _).le
      _ = 1 / (2 * σ) := hcancel
  have hsum_final : ∑ b : Fin m, (∑ r : Fin d, (v b r).normSq) *
        (rpowa (tVal k₀ b.val) (2 * σ) *
          ∑ a : Fin m, if b.val < a.val then rpowa (tVal k₀ a.val) (-1 - 2 * σ) else 0) ≤
      (1 / (2 * σ)) * ∑ b : Fin m, ∑ r : Fin d, (v b r).normSq := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [mul_comm (1 / (2 * σ))]
    exact mul_le_mul_of_nonneg_left (htele_b b) (Finset.sum_nonneg fun _ _ => C2.normSq_nonneg _)
  calc V * (d : ℝ) * ∑ b : Fin m, (∑ r : Fin d, (v b r).normSq) *
        (rpowa (tVal k₀ b.val) (2 * σ) *
          ∑ a : Fin m, if b.val < a.val then rpowa (tVal k₀ a.val) (-1 - 2 * σ) else 0)
    ≤ V * (d : ℝ) * ((1 / (2 * σ)) * ∑ b : Fin m, ∑ r : Fin d, (v b r).normSq) :=
        mul_le_mul_of_nonneg_left hsum_final (mul_nonneg hV (Nat.cast_nonneg d))
    _ = V * (d : ℝ) / (2 * σ) * ∑ b : Fin m, ∑ r : Fin d, (v b r).normSq := by ring

lemma S_op_norm_le {d : ℕ} (alg : NonAdaptiveAlgorithm d) {lam V : ℝ}
    (hV : 0 ≤ V) (k₀ m : ℕ) {s : C2} (hs : 0 < s.re)
    (hv : ∀ k ≥ k₀, ∑ j ∈ Finset.range k, frobSq (KMat alg lam k j) ≤ V * (d : ℝ) / ((k : ℝ) + 1))
    (v : Fin m → Fin d → C2) :
    cVecNorm (SOp alg lam k₀ m s v) ≤ Real.sqrt (V * (d : ℝ) / (2 * s.re)) * cVecNorm v := by
  unfold cVecNorm
  rw [← Real.sqrt_mul (div_nonneg (mul_nonneg hV (Nat.cast_nonneg d)) (by linarith))]
  exact Real.sqrt_le_sqrt (S_op_normSq_le alg hV k₀ m hs hv v)

/-- Divergence of the shifted harmonic sum `∑ a : Fin m, 1 / (k₀ + a + 1)` as `m → ∞`. -/
lemma harmonicTail_diverges (k₀ : ℕ) (R : ℝ) :
    ∃ m : ℕ, 1 ≤ m ∧ R < ∑ a : Fin m, 1 / tVal k₀ a := by
  obtain ⟨p, hp⟩ := exists_nat_gt (2 * (R + (k₀ : ℝ)))
  refine ⟨2 ^ p, Nat.one_le_two_pow, ?_⟩
  have hsum_eq : ∑ a : Fin (2 ^ p), 1 / tVal k₀ a =
      ∑ n ∈ Finset.Ico k₀ (k₀ + 2 ^ p), 1 / ((n : ℝ) + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun a => 1 / tVal k₀ a)]
    refine Finset.sum_bij (fun a _ => k₀ + a) ?_ ?_ ?_ ?_
    · intro a ha
      exact Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp ha; omega⟩
    · intro a₁ _ a₂ _ h; omega
    · intro n hn
      rcases Finset.mem_Ico.mp hn with ⟨h1, h2⟩
      refine ⟨n - k₀, Finset.mem_range.mpr (by omega), ?_⟩; omega
    · intro a _; unfold tVal; push_cast; ring
  have hprefix : ∑ n ∈ Finset.range k₀, 1 / ((n : ℝ) + 1) ≤ (k₀ : ℝ) := by
    calc ∑ n ∈ Finset.range k₀, 1 / ((n : ℝ) + 1)
      ≤ ∑ _n ∈ Finset.range k₀, (1 : ℝ) := Finset.sum_le_sum fun n _ => by
          exact (div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr (by
            linarith [Nat.cast_nonneg (α := ℝ) n])
      _ = (k₀ : ℝ) := by simp
  have htotal : ∑ n ∈ Finset.range (2 ^ p), 1 / ((n : ℝ) + 1) ≤
      (∑ n ∈ Finset.range k₀, 1 / ((n : ℝ) + 1)) + ∑ n ∈ Finset.Ico k₀ (k₀ + 2 ^ p),
        1 / ((n : ℝ) + 1) := by
    rw [Finset.sum_range_add_sum_Ico _ (Nat.le_add_right k₀ (2 ^ p))]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_add_left (2 ^ p) k₀))
      (fun n _ _ => by positivity)
  have horesme := harmonic_two_pow_ge p
  rw [hsum_eq]
  linarith

/-- Lower bound on the Mellin test function at `s = 1 / 2`:
`∑_{a < m} (1 / t_a) * ∑_{b < a} K_μ(k₀ + a, k₀ + b)_{0,0} ≥ Z_sq - 3 * (B + √(k₀ V d))`. -/
lemma mellin_test_at_half_ge {d : ℕ} (alg : NonAdaptiveAlgorithm d)
    {μ V B : ℝ} (hd : 0 < d) (hV : 0 ≤ V) (hB : 0 ≤ B) (k₀ m : ℕ)
    (hv_μ : ∀ k ≥ k₀, ∑ j ∈ Finset.range k, frobSq (KMat alg μ k j) ≤ V * (d : ℝ) / ((k : ℝ) + 1))
    (hb_μ : ∀ k ≥ k₀, frobSq (CMat alg μ k) ≤ B ^ 2 / ((k : ℝ) + 1)) :
    (∑ a : Fin m, 1 / tVal k₀ a) - 3 * (B + Real.sqrt ((k₀ : ℝ) * V * (d : ℝ))) ≤
      ∑ a : Fin m, (1 / tVal k₀ a) *
        ∑ b : Fin m,
          if b.val < a.val then KMat alg μ (k₀ + a.val) (k₀ + b.val) ⟨0, hd⟩ ⟨0, hd⟩ else 0 :=
          by
  let i0 : Fin d := ⟨0, hd⟩
  have hrow_a : ∀ a : Fin m,
      1 - (B + Real.sqrt ((k₀ : ℝ) * V * (d : ℝ))) / Real.sqrt (tVal k₀ a.val) ≤
        ∑ b : Fin m, if b.val < a.val then KMat alg μ (k₀ + a.val) (k₀ + b.val) i0 i0 else 0 := by
    intro a
    have hta : 0 < tVal k₀ a.val := tVal_pos k₀ a.val
    have ht_eq : ((k₀ + a.val : ℕ) : ℝ) + 1 = tVal k₀ a.val := by unfold tVal; push_cast; ring
    -- Split `1 - CMat(k₀ + a)_{0,0} = ∑_{j < k₀} K + ∑_{b < a} K`
    have hC_id : (CMat alg μ (k₀ + a.val)) i0 i0 =
        1 - ∑ j ∈ Finset.range (k₀ + a.val), KMat alg μ (k₀ + a.val) j i0 i0 := by
      unfold CMat
      rw [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.sum_apply]
    have hsplit : ∑ j ∈ Finset.range (k₀ + a.val), KMat alg μ (k₀ + a.val) j i0 i0 =
        (∑ j ∈ Finset.range k₀, KMat alg μ (k₀ + a.val) j i0 i0) +
        ∑ b : Fin m, if b.val < a.val then KMat alg μ (k₀ + a.val) (k₀ + b.val) i0 i0 else 0 := by
      rw [← Finset.sum_range_add_sum_Ico _ (Nat.le_add_right k₀ a.val)]
      congr 1
      rw [← Finset.sum_filter]
      symm
      refine Finset.sum_bij (fun (b : Fin m) _ => k₀ + b.val) ?_ ?_ ?_ ?_
      · intro b hb; have hba := (Finset.mem_filter.mp hb).2
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro b₁ _ b₂ _ h; exact Fin.ext (by omega)
      · intro j hj
        rcases Finset.mem_Ico.mp hj with ⟨h1, h2⟩
        refine ⟨⟨j - k₀, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, ?_⟩
        dsimp only; omega
      · intro b _; rfl
    -- Bound 1: `|CMat(k₀ + a)_{0,0}| ≤ B / √(t_a)`
    have hC_bound : |(CMat alg μ (k₀ + a.val)) i0 i0| ≤ B / Real.sqrt (tVal k₀ a.val) := by
      have hsq : ((CMat alg μ (k₀ + a.val)) i0 i0) ^ 2 ≤ B ^ 2 / tVal k₀ a.val := by
        have h1 : ((CMat alg μ (k₀ + a.val)) i0 i0) ^ 2 ≤ frobSq (CMat alg μ (k₀ + a.val)) := by
          unfold frobSq
          exact le_trans (Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i0))
            (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun _ _ =>
              sq_nonneg _) (Finset.mem_univ i0))
        have h2 := hb_μ (k₀ + a.val) (Nat.le_add_right k₀ a.val)
        rw [ht_eq] at h2
        exact le_trans h1 h2
      have hsqrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_div (sq_nonneg B), Real.sqrt_sq hB] at hsqrt
    -- Bound 2: `|∑_{j < k₀} K_μ(k₀ + a, j)_{0,0}| ≤ √(k₀ V d) / √(t_a)`
    have hpref_bound : |∑ j ∈ Finset.range k₀, KMat alg μ (k₀ + a.val) j i0 i0| ≤
        Real.sqrt ((k₀ : ℝ) * V * (d : ℝ)) / Real.sqrt (tVal k₀ a.val) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range k₀)
        (fun _ => (1 : ℝ)) (fun j => KMat alg μ (k₀ + a.val) j i0 i0)
      have hsq_le : (∑ j ∈ Finset.range k₀, KMat alg μ (k₀ + a.val) j i0 i0) ^ 2 ≤
          ((k₀ : ℝ) * V * (d : ℝ)) / tVal k₀ a.val := by
        have hsum_k : ∑ j ∈ Finset.range k₀, (KMat alg μ (k₀ + a.val) j i0 i0) ^ 2 ≤
            V * (d : ℝ) / tVal k₀ a.val := by
          have h1 : ∑ j ∈ Finset.range k₀, (KMat alg μ (k₀ + a.val) j i0 i0) ^ 2 ≤
              ∑ j ∈ Finset.range k₀, frobSq (KMat alg μ (k₀ + a.val) j) :=
            Finset.sum_le_sum fun j _ => by
              unfold frobSq
              exact le_trans (Finset.single_le_sum (fun r _ => sq_nonneg _) (Finset.mem_univ i0))
                (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun _ _ =>
                  sq_nonneg _) (Finset.mem_univ i0))
          have h2 : ∑ j ∈ Finset.range k₀, frobSq (KMat alg μ (k₀ + a.val) j) ≤
              ∑ j ∈ Finset.range (k₀ + a.val), frobSq (KMat alg μ (k₀ + a.val) j) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_add_right k₀ a.val))
              (fun _ _ _ => frobSq_nonneg _)
          have h3 := hv_μ (k₀ + a.val) (Nat.le_add_right k₀ a.val)
          rw [ht_eq] at h3
          exact le_trans h1 (le_trans h2 h3)
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          mul_one] at hcs
        calc (∑ j ∈ Finset.range k₀, KMat alg μ (k₀ + a.val) j i0 i0) ^ 2
          ≤ (k₀ : ℝ) * ∑ j ∈ Finset.range k₀, (KMat alg μ (k₀ + a.val) j i0 i0) ^ 2 := hcs
          _ ≤ (k₀ : ℝ) * (V * (d : ℝ) / tVal k₀ a.val) :=
            mul_le_mul_of_nonneg_left hsum_k (Nat.cast_nonneg k₀)
          _ = ((k₀ : ℝ) * V * (d : ℝ)) / tVal k₀ a.val := by ring
      have hsqrt := Real.sqrt_le_sqrt hsq_le
      have hnn_num : 0 ≤ (k₀ : ℝ) * V * (d : ℝ) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg k₀) hV) (Nat.cast_nonneg d)
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_div hnn_num] at hsqrt
    have h1 := (abs_le.mp hC_bound).2
    have h2 := (abs_le.mp hpref_bound).2
    have hdiv_add : (B + Real.sqrt ((k₀ : ℝ) * V * (d : ℝ))) / Real.sqrt (tVal k₀ a.val) =
        B / Real.sqrt (tVal k₀ a.val) +
          Real.sqrt ((k₀ : ℝ) * V * (d : ℝ)) / Real.sqrt (tVal k₀ a.val) := by ring
    linarith
  have hsum_step :
      (∑ a : Fin m, 1 / tVal k₀ a) -
        (B + Real.sqrt ((k₀ : ℝ) * V * (d : ℝ))) *
          ∑ a : Fin m, 1 / (tVal k₀ a * Real.sqrt (tVal k₀ a)) ≤
      ∑ a : Fin m, (1 / tVal k₀ a) *
        ∑ b : Fin m, if b.val < a.val then KMat alg μ (k₀ + a.val) (k₀ + b.val) i0 i0 else 0 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    have hmul :=
      mul_le_mul_of_nonneg_left (hrow_a a) (div_nonneg zero_le_one (tVal_pos k₀ a.val).le)
    have hlhs : 1 / tVal k₀ a.val - (B + Real.sqrt ((k₀ : ℝ) * V * (d : ℝ))) *
          (1 / (tVal k₀ a.val * Real.sqrt (tVal k₀ a.val))) =
        1 / tVal k₀ a.val *
          (1 - (B + Real.sqrt ((k₀ : ℝ) * V * (d : ℝ))) / Real.sqrt (tVal k₀ a.val)) := by ring
    rwa [hlhs]
  have h3halves : ∑ a : Fin m, 1 / (tVal k₀ a * Real.sqrt (tVal k₀ a)) ≤ 3 := by
    have hsub : ∑ a : Fin m, 1 / (tVal k₀ a * Real.sqrt (tVal k₀ a)) ≤
        ∑ n ∈ Finset.Ico 1 (k₀ + m + 1), 1 / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
      let g : Fin m → ℕ := fun a => k₀ + a.val + 1
      have hinj : ∀ a₁ ∈ (Finset.univ : Finset (Fin m)), ∀ a₂ ∈ (Finset.univ : Finset (Fin m)),
          g a₁ = g a₂ → a₁ = a₂ := by intro a₁ _ a₂ _ h; dsimp only [g] at h; exact Fin.ext (by
            omega)
      have hmaps : Finset.univ.image g ⊆ Finset.Ico 1 (k₀ + m + 1) := by
        rw [Finset.image_subset_iff]
        intro a _; exact Finset.mem_Ico.mpr ⟨by dsimp only [g]; omega, by dsimp only [g]; omega⟩
      have himg : ∑ a : Fin m, 1 / (tVal k₀ a * Real.sqrt (tVal k₀ a)) =
          ∑ n ∈ Finset.univ.image g, 1 / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
        rw [Finset.sum_image (fun a₁ ha₁ a₂ ha₂ h => hinj a₁ ha₁ a₂ ha₂ h)]; rfl
      rw [himg]
      exact Finset.sum_le_sum_of_subset_of_nonneg hmaps (fun _ _ _ => by positivity)
    exact le_trans hsub (sum_Ico_rpow_neg_three_halves_le (k₀ + m + 1))
  have hCnn : 0 ≤ B + Real.sqrt ((k₀ : ℝ) * V * (d : ℝ)) := add_nonneg hB (Real.sqrt_nonneg _)
  have hmul3 := mul_le_mul_of_nonneg_left h3halves hCnn
  linarith


end SolveAll.NonAdaptiveAlgorithmsQueryBadPoints

end

end Papers.colt19_bad_queries
