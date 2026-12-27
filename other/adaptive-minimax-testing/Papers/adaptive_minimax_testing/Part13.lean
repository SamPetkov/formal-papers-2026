module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Two-Sided Non-Asymptotic Kraft Duality and Adaptive Minimax Testing over
Noncompact and Anisotropic Sobolev Classes",
Hexagon 2612.01046v1 (2 December 2026), https://hexagonmath.org/2612.01046v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/adaptive-minimax-testing-lean/tree/fb61616fd1f7e02d471cc3955397adea2d097ef3
-/

public import Papers.adaptive_minimax_testing.Part12

/-!
# Two-Sided Non-Asymptotic Kraft Duality and Adaptive Minimax Testing over Noncompact and
Anisotropic Sobolev Classes (Part 13)

Part 13 of 19 of the Lean 4 formalization of Hexagon `2612.01046v1`.
-/

namespace Papers.adaptive_minimax_testing

@[expose] public section

open scoped BigOperators ENNReal Topology
open Filter Set Finset
namespace SolveAll.AdaptiveMinimaxNonparametricTesting
section IsotropicNoncompact

/-- **Lemma L7.4 (Part 2): Sharp `d`-independent noncompact worst-case lower bound on `(0, ∞)`.** -/
lemma noncompact_worstcase_lower {d : ℕ} (hd : 1 ≤ d) {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hαβ : α + β < 1) :
    ∃ N0 : ℝ, rexp 2 ≤ N0 ∧
      ∀ (n L : ℝ), 0 < n → 0 < L → N0 ≤ n * L ^ 2 →
        ∀ (cn : ℝ → ℝ) (C : ℝ), (∀ s : ℝ, 0 < s → 0 < cn s ∧ cn s ≤ C) →
          Achievable n L α β (fun s j => rpow (isoSeq d hd j) s) {s : ℝ | 0 < s}
            (fun s => cn s * minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s)) →
          rpow (1 / (16 * (cUp α β) ^ 2)) (1 / 4) * rpow (rlog (rlog (n * L ^ 2))) (1 / 4) ≤ C := by
  classical
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hC0 : 0 < leCamC0 α β := leCamC0_pos hαβ
  have hδ : 0 < leCamDelta α β := leCamDelta_pos hαβ
  have hcUp1 : 1 < cUp α β := one_lt_cUp hα0 hα1 hβ0 hβ1
  have ha0 : isoSeq d hd 0 = 1 := isoSeq_zero d hd
  have hamono : Monotone (isoSeq d hd) := isoSeq_mono d hd
  have hatop : Tendsto (isoSeq d hd) atTop atTop := isoSeq_tendsto d hd
  have ha1 : ∀ j, 1 ≤ isoSeq d hd j := fun j => ha0 ▸ hamono (Nat.zero_le j)
  have ha_pos : ∀ j, 0 < isoSeq d hd j := fun j => lt_of_lt_of_le zero_lt_one (ha1 j)
  let lamd : ℝ := 1 + rlog 2 / (2 * (d : ℝ))
  have hloglam : rlog 2 / (4 * (d : ℝ)) ≤ rlog lamd := by
    have hx0 : 0 ≤ rlog 2 / (2 * (d : ℝ)) := div_nonneg rlog_two_pos.le (by positivity)
    have hx1 : rlog 2 / (2 * (d : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)];
        linarith [rlog_two_lt_one, show (1 : ℝ) ≤ (d : ℝ) by exact_mod_cast hd]
    have := rlog_one_add_ge_half hx0 hx1
    linarith [show rlog 2 / (2 * (d : ℝ)) / 2 = rlog 2 / (4 * (d : ℝ)) by ring]
  have hloglam_pos : 0 < rlog lamd := lt_of_lt_of_le (div_pos rlog_two_pos (by positivity)) hloglam
  -- Choose an explicit large `Y0 ≥ e^2` such that for all `y = rlog X ≥ Y0`:
  let K_B : ℝ := max 1 (2 * Real.sqrt 2 * cUp α β)
  let K_S : ℝ := (8 / rlog 2) * (rlog K_B + 4) + 3
  let K_d : ℝ :=
    (4 * (d : ℝ) / rlog 2) * (rlog K_B + 4) * (1 + max 0 (rlog2 (5 * (d : ℝ)))) + rlog2 K_B +
    4 / rlog 2 + 1
  let Y0 : ℝ := max (rexp 2) (max (rpow (2 * K_S) 8)
    (max (rpow (4 * rlog 2 * K_d) 4)
      (max (rpow (4 * rlog 2 * ((mMinIso d : ℝ) + 2)) (4 / 3))
        (rpow (8 * leCamC0 α β) 4))))
  refine ⟨rexp Y0,
    rexp_mono (le_trans (by
    linarith [two_lt_rexp_one, one_le_rexp (by norm_num : (0 : ℝ) ≤ 2), add_one_le_rexp (2 : ℝ)] :
    (2 : ℝ) ≤ rexp 2) (le_max_left _ _)), ?_⟩
  intro n L hn hL hX_ge cn C hcn hach
  let X : ℝ := n * L ^ 2
  let y : ℝ := rlog X
  have hy_ge : Y0 ≤ y := by
    have h1 := rlog_le_rlog (rexp_pos Y0) hX_ge
    rwa [rlog_rexp] at h1
  have hy_gt_e2 : rexp 2 ≤ y := (le_max_left _ _).trans hy_ge
  have hy_pos : 0 < y := lt_of_lt_of_le (rexp_pos 2) hy_gt_e2
  have hlogy_ge2 : 2 ≤ rlog y := by
    have := rlog_le_rlog (rexp_pos 2) hy_gt_e2; rwa [rlog_rexp] at this
  have hlogy_pos : 0 < rlog y := by linarith
  -- Prove `1 ≤ C` from achievability at `s = 1`
  have hC_ge1 : 1 ≤ C := by
    have hmr1_pos : 0 < minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) 1) := by
      have hlb :=
        (nonAdaptive_minimax_exact hn hL hα0 hα1 hβ0 hβ1 hαβ zero_lt_one ha0 hamono hatop).2.1
      have hpr_pos : 0 < nonAdaptProxy n L (isoSeq d hd) 1 := by
        unfold nonAdaptProxy; refine lt_min (sq_pos_of_pos hL) ?_
        refine lt_of_lt_of_le (div_pos zero_lt_one hn) (le_ciInf fun k => ?_)
        have h1 : (1 : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) := by
          rw [Real.one_le_sqrt]; exact_mod_cast Nat.succ_pos k
        linarith [div_le_div_of_nonneg_right h1 hn.le,
          mul_nonneg (sq_nonneg L) (rpow_nonneg (ha_pos (k + 1)) (-1))]
      by_contra hle; push Not at hle
      have h0 : minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) 1) = 0 :=
        le_antisymm hle (minimaxRadius_nonneg _ _ _ _ _)
      rw [h0, zero_pow (by norm_num)] at hlb; nlinarith [cLow_pos hαβ]
    have hach1 : Achievable n L α β (fun _ : Unit => fun j => rpow (isoSeq d hd j) 1) Set.univ
        (fun _ => cn 1 * minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) 1)) := by
      rcases hach with ⟨ψ, hψ, hI, hII⟩
      exact ⟨ψ, hψ, hI, fun _ _ θ hθ =>
        hII 1 (show (1 : ℝ) ∈ {s : ℝ | 0 < s} from (zero_lt_one : (0 : ℝ) < 1)) θ hθ⟩
    have hle := minimaxRadius_le_of_achievable (mul_pos (hcn 1 zero_lt_one).1 hmr1_pos) hach1
    have h1 : 1 ≤ cn 1 := by
      by_contra hlt; push Not at hlt
      have := mul_lt_mul_of_pos_right hlt hmr1_pos
      linarith
    exact h1.trans (hcn 1 zero_lt_one).2
  -- By contradiction, assume `C < (1 / (16 cUp²))^{1/4} * (rlog y)^{1/4}`
  by_contra hC_lt; push Not at hC_lt
  have hC_lt_ly : C < rpow (rlog y) (1 / 4) := by
    have hlt1 : rpow (1 / (16 * (cUp α β) ^ 2)) (1 / 4) < 1 := by
      have hpos16 : (0 : ℝ) < 1 / (16 * (cUp α β) ^ 2) :=
        div_pos zero_lt_one (mul_pos (by norm_num) (sq_pos_of_pos (by linarith)))
      have hlt16 : 1 / (16 * (cUp α β) ^ 2) < 1 := by
        rw [div_lt_one (mul_pos (by norm_num) (sq_pos_of_pos (by linarith)))]
        have : (1 : ℝ) ≤ (cUp α β) ^ 2 := one_le_pow₀ hcUp1.le
        linarith
      calc rpow (1 / (16 * (cUp α β) ^ 2)) (1 / 4)
          < rpow 1 (1 / 4) := rpow_lt_rpow hpos16 hlt16 (by norm_num)
        _ = 1 := one_rpow (1 / 4)
    calc C < rpow (1 / (16 * (cUp α β) ^ 2)) (1 / 4) * rpow (rlog y) (1 / 4) := hC_lt
      _ < 1 * rpow (rlog y) (1 / 4) := mul_lt_mul_of_pos_right hlt1 (rpow_pos hlogy_pos _)
      _ = rpow (rlog y) (1 / 4) := one_mul _
  let ρ : ℝ → ℝ := fun s => C * minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s)
  have hach_C : Achievable n L α β (fun s j => rpow (isoSeq d hd j) s) {s : ℝ | 0 < s} ρ :=
    hach.mono_radius fun s hs => ⟨mul_nonneg (hcn s hs).1.le (minimaxRadius_nonneg _ _ _ _ _),
      mul_le_mul_of_nonneg_right (hcn s hs).2 (minimaxRadius_nonneg _ _ _ _ _)⟩
  have hρ_pos : ∀ s : ℝ, 0 < s → 0 < ρ s := fun s hs => by
    have hlb := (nonAdaptive_minimax_exact hn hL hα0 hα1 hβ0 hβ1 hαβ hs ha0 hamono hatop).2.1
    have hpr_pos : 0 < nonAdaptProxy n L (isoSeq d hd) s := by
      unfold nonAdaptProxy; refine lt_min (sq_pos_of_pos hL) ?_
      refine lt_of_lt_of_le (div_pos zero_lt_one hn) (le_ciInf fun k => ?_)
      have h1 : (1 : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) := by
        rw [Real.one_le_sqrt]; exact_mod_cast Nat.succ_pos k
      linarith [div_le_div_of_nonneg_right h1 hn.le,
        mul_nonneg (sq_nonneg L) (rpow_nonneg (ha_pos (k + 1)) (-s))]
    have hmr_pos : 0 < minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s) := by
      by_contra hle; push Not at hle
      have h0 : minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s) = 0 :=
        le_antisymm hle (minimaxRadius_nonneg _ _ _ _ _)
      rw [h0, zero_pow (by norm_num)] at hlb
      have := mul_pos (cLow_pos hαβ) hpr_pos; linarith
    exact mul_pos (by linarith) hmr_pos
  let Bc : ℝ := 2 * Real.sqrt 2 * C ^ 2 * cUp α β
  have hBc_gt1 : 1 < Bc := by
    have hs2 : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
    have hC2 : 1 ≤ C ^ 2 := one_le_pow₀ hC_ge1
    have h1 : 1 < 2 * Real.sqrt 2 := by linarith only [hs2]
    have h2 : 1 < 2 * Real.sqrt 2 * C ^ 2 :=
      lt_of_lt_of_le h1 (le_mul_of_one_le_right (by linarith only [h1]) hC2)
    dsimp only [Bc];
      exact lt_of_lt_of_le h2 (le_mul_of_one_le_right (by linarith only [h2]) hcUp1.le)
  let S0 : ℝ := max 1 (rlog Bc / rlog lamd)
  have hS0_ge1 : 1 ≤ S0 := le_max_left _ _
  let M_max : ℕ := Nat.floor ((rlog2 X / 2) / rpow y (1 / 4))
  obtain ⟨hS0_div_d, hshift_le, hM_sub_ge⟩ :=
    noncompact_params_bounds hd hα0 hα1 hβ0 hβ1 hαβ (mul_pos hn (sq_pos_of_pos hL)) hC_ge1 hy_ge
      hC_lt_ly
  let Shells : Finset ℕ := Finset.Icc (mMinIso d) M_max
  have hshell_ok : ∀ m ∈ Shells, ∃ s > 0,
      s ∈ activeSet L (fun s j => rpow (isoSeq d hd j) s) {s : ℝ | 0 < s} (isoBlockR m) ρ ∧
      blockExponent n (isoBlockR m).card (ρ s) ≤ 8 * (cUp α β) ^ 2 * C ^ 4 := by
    intro m hm
    have hm_lo : mMinIso d ≤ m := (Finset.mem_Icc.mp hm).1
    have hm_hi : m ≤ M_max := (Finset.mem_Icc.mp hm).2
    have hfeas : Bc * Real.sqrt ((2 : ℝ) ^ m) * rpow (isoSeq d hd (2 ^ m - 1)) S0 ≤ X := by
      have hLHS_pos : 0 < Bc * Real.sqrt ((2 : ℝ) ^ m) * rpow (isoSeq d hd (2 ^ m - 1)) S0 :=
        mul_pos (mul_pos (by linarith) (Real.sqrt_pos.mpr (by positivity))) (rpow_pos (ha_pos _) _)
      have hX_pos : 0 < X := mul_pos hn (sq_pos_of_pos hL)
      suffices hlog : rlog2 (Bc * Real.sqrt ((2 : ℝ) ^ m) * rpow (isoSeq d hd (2 ^ m - 1)) S0) ≤
        rlog2 X by
        rw [← rpow_two_rlog2 hLHS_pos, ← rpow_two_rlog2 hX_pos]
        exact rpow_le_rpow_of_exponent_le (by norm_num) hlog
      rw [rlog2_mul (mul_pos (by
        linarith) (Real.sqrt_pos.mpr (by positivity))) (rpow_pos (ha_pos _) _),
        rlog2_mul (by linarith) (Real.sqrt_pos.mpr (by positivity)), rlog2_rpow (ha_pos _)]
      have hsqrt_l : rlog2 (Real.sqrt ((2 : ℝ) ^ m)) = (m : ℝ) / 2 := by
        unfold rlog2; rw [rlog_sqrt (by positivity), rlog_pow (by norm_num) m];
          field_simp [rlog_two_pos.ne']
      have ha_ub : rlog2 (isoSeq d hd (2 ^ m - 1)) ≤
        max 0 (rlog2 (5 * (d : ℝ))) + 2 * (m : ℝ) / (d : ℝ) := by
        have hsand := (isoSeq_sandwich hd (Nat.one_le_pow m 2 (by norm_num))).2.1
        have h1 := rlog2_mono (ha_pos _) hsand
        rw [rlog2_mul (by positivity) (rpow_pos (by positivity) _), rlog2_rpow (by
          positivity)] at h1
        have h2 : rlog2 (((2 ^ m : ℕ) : ℝ)) = (m : ℝ) := by push_cast; exact rlog2_pow_two m
        rw [h2] at h1
        linarith [le_max_right 0 (rlog2 (5 * (d : ℝ))),
          show 2 / (d : ℝ) * (m : ℝ) = 2 * (m : ℝ) / (d : ℝ) by ring]
      have hm_le_real : (m : ℝ) ≤ (rlog2 X / 2) / rpow y (1 / 4) :=
        (by exact_mod_cast hm_hi : (m : ℝ) ≤
              (M_max :
              ℝ)).trans
              (Nat.floor_le (div_nonneg (div_nonneg (div_nonneg hy_pos.le rlog_two_pos.le) (by
              norm_num)) (rpow_nonneg hy_pos _)))
      have hm_prod : (m : ℝ) * (2 * S0 / (d : ℝ) + 1 / 2) ≤ (1 / 2) * rlog2 X := by
        calc (m : ℝ) * (2 * S0 / (d : ℝ) + 1 / 2)
            ≤ ((rlog2 X / 2) / rpow y (1 / 4)) * rpow y (1 / 4) :=
              mul_le_mul hm_le_real hS0_div_d (by
                linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (by
                linarith : 0 ≤ S0)) hd_pos.le])
                (div_nonneg (div_nonneg (div_nonneg hy_pos.le rlog_two_pos.le) (by
                  norm_num)) (rpow_nonneg hy_pos _))
          _ = (1 / 2) * rlog2 X := by
              have hrp : rpow y (1 / 4) ≠ 0 := (rpow_pos hy_pos (1 / 4)).ne'
              field_simp [hrp]
      rw [hsqrt_l]
      have hS0a := mul_le_mul_of_nonneg_left ha_ub (by linarith : 0 ≤ S0)
      linarith [show S0 * (max 0 (rlog2 (5 * (d : ℝ))) + 2 * (m : ℝ) / (d : ℝ)) + (m : ℝ) / 2 =
          S0 * max 0 (rlog2 (5 * (d : ℝ))) + (m : ℝ) * (2 * S0 / (d : ℝ) + 1 / 2) by ring]
    exact noncompact_shell_witness hd hα0 hα1 hβ0 hβ1 hαβ hn hL hC_ge1 hm_lo hfeas
  -- Apply Kraft necessity (Lemma L7.1) over `Shells`!
  have hkraft :=
    (isotropic_kraft_duality hn hL hα0 hβ0 hαβ ha0 hamono hatop (fun _ hs => hs) hρ_pos).1 hach_C
  have hsum_le :
    (∑ m ∈ Shells,
    kraftTerm (kraftScale n L (fun s j =>
    rpow (isoSeq d hd j) s) {s : ℝ | 0 < s} (isoBlockR m) ρ)) ≤
      ENNReal.ofReal (leCamC0 α β) :=
    (sum_le_tsum Shells).trans hkraft
  have hE_pos : 0 < 8 * (cUp α β) ^ 2 * C ^ 4 :=
    mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (by linarith))) (pow_pos (by linarith) 4)
  have hterm_ge : ∀ m ∈ Shells, ENNReal.ofReal (rexp (8 * (cUp α β) ^ 2 * C ^ 4) - 1)⁻¹ ≤
      kraftTerm (kraftScale n L (fun s j =>
        rpow (isoSeq d hd j) s) {s : ℝ | 0 < s} (isoBlockR m) ρ) := by
    intro m hm
    obtain ⟨sm, _, hact, hub⟩ := hshell_ok m hm
    have hsc_le :
      kraftScale n L (fun s j => rpow (isoSeq d hd j) s) {s : ℝ | 0 < s} (isoBlockR m) ρ ≤
        ENNReal.ofReal (8 * (cUp α β) ^ 2 * C ^ 4) :=
      (biInf_le _ hact).trans (ENNReal.ofReal_le_ofReal hub)
    have hkt := kraftTerm_antitone hsc_le
    rwa [kraftTerm_ofReal hE_pos] at hkt
  have hcard_le : ENNReal.ofReal ((Shells.card : ℝ) * (rexp (8 * (cUp α β) ^ 2 * C ^ 4) - 1)⁻¹) ≤
      ENNReal.ofReal (leCamC0 α β) := by
    calc ENNReal.ofReal ((Shells.card : ℝ) * (rexp (8 * (cUp α β) ^ 2 * C ^ 4) - 1)⁻¹)
        = ∑ _m ∈ Shells, ENNReal.ofReal (rexp (8 * (cUp α β) ^ 2 * C ^ 4) - 1)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ∑ m ∈ Shells,
        kraftTerm (kraftScale n L (fun s j =>
        rpow (isoSeq d hd j) s) {s : ℝ | 0 < s} (isoBlockR m) ρ) :=
          Finset.sum_le_sum hterm_ge
      _ ≤ ENNReal.ofReal (leCamC0 α β) := hsum_le
  have hreal := (ENNReal.ofReal_le_ofReal_iff hC0.le).mp hcard_le
  have hcard_eq : (Shells.card : ℝ) = ((M_max + 1 - mMinIso d : ℕ) : ℝ) := by
    dsimp only [Shells]; rw [Nat.card_Icc]
  rw [hcard_eq] at hreal
  have hexp_ge : 1 + ((M_max + 1 - mMinIso d : ℕ) : ℝ) / leCamC0 α β ≤
    rexp (8 * (cUp α β) ^ 2 * C ^ 4) := by
    have hpos : 0 < rexp (8 * (cUp α β) ^ 2 * C ^ 4) - 1 := by linarith [one_lt_rexp hE_pos]
    have h1 : ((M_max + 1 - mMinIso d : ℕ) : ℝ) ≤
      leCamC0 α β * (rexp (8 * (cUp α β) ^ 2 * C ^ 4) - 1) := by
      have := mul_le_mul_of_nonneg_right hreal hpos.le
      rwa [mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one] at this
    have h2 := (div_le_iff₀ hC0).mpr (by
      linarith : ((M_max + 1 - mMinIso d : ℕ) : ℝ) ≤
      (rexp (8 * (cUp α β) ^ 2 * C ^ 4) - 1) * leCamC0 α β)
    linarith
  have hy12_le : rpow y (1 / 2) ≤ 1 + ((M_max + 1 - mMinIso d : ℕ) : ℝ) / leCamC0 α β := by
    have h8C0_pos : 0 < 8 * leCamC0 α β := mul_pos (by norm_num) hC0
    have h8C0 : 8 * leCamC0 α β ≤ rpow y (1 / 4) := by
      have h1 : rpow (8 * leCamC0 α β) 4 ≤ y :=
        ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
          (le_max_right _ _)).trans hy_ge
      have h2 := rpow_le_rpow (rpow_pos h8C0_pos 4) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rwa [rpow_mul h8C0_pos, show (4 : ℝ) * (1 / 4) = 1 by ring, rpow_one h8C0_pos] at h2
    have hdiv : rpow y (1 / 2) ≤ ((1 / 4 : ℝ) * rpow y (3 / 4)) / leCamC0 α β := by
      rw [le_div_iff₀ hC0]
      have hprod : rpow y (1 / 2) * rpow y (1 / 4) = rpow y (3 / 4) := by
        rw [← rpow_add hy_pos]; congr 1; norm_num
      have hmul := mul_le_mul_of_nonneg_left h8C0 (rpow_nonneg hy_pos (1 / 2))
      rw [hprod] at hmul
      have hrew : rpow y (1 / 2) * (8 * leCamC0 α β) = 8 * (rpow y (1 / 2) * leCamC0 α β) := by ring
      have hnn : 0 ≤ rpow y (3 / 4) := rpow_nonneg hy_pos (3 / 4)
      linarith only [hmul, hrew, hnn]
    linarith [div_le_div_of_nonneg_right hM_sub_ge hC0.le]
  have hlog_ge : (1 / 2 : ℝ) * rlog y ≤ 8 * (cUp α β) ^ 2 * C ^ 4 := by
    have h1 := rlog_le_rlog (rpow_pos hy_pos (1 / 2)) (hy12_le.trans hexp_ge)
    rwa [rlog_rpow hy_pos, rlog_rexp] at h1
  have hC4_lt : 8 * (cUp α β) ^ 2 * C ^ 4 < (1 / 2 : ℝ) * rlog y := by
    have hpos16 : (0 : ℝ) < 1 / (16 * (cUp α β) ^ 2) :=
      div_pos zero_lt_one (mul_pos (by
      norm_num) (sq_pos_of_pos (by linarith only [hcUp1] : 0 < cUp α β)))
    have h1 := pow_lt_pow_left₀ hC_lt (by linarith only [hC_ge1]) (by norm_num : 4 ≠ 0)
    rw [mul_pow, ← rpow_natCast (rpow_pos hpos16 _) 4, rpow_mul hpos16,
      ← rpow_natCast (rpow_pos hlogy_pos _) 4, rpow_mul hlogy_pos,
      show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num, rpow_one hpos16, rpow_one hlogy_pos] at h1
    have hmul :=
      mul_lt_mul_of_pos_left h1 (mul_pos (by
      norm_num : (0 : ℝ) < 8) (sq_pos_of_pos (by linarith only [hcUp1] : 0 < cUp α β)))
    have hrew : 8 * (cUp α β) ^ 2 * (1 / (16 * (cUp α β) ^ 2) * rlog y) = (1 / 2 : ℝ) * rlog y := by
      field_simp [(by linarith only [hcUp1] : cUp α β ≠ 0)]; ring
    linarith only [hmul, hrew]
  linarith only [hlog_ge, hC4_lt]

/-- Helper for L7.4(3): uniform polynomial non-adaptive upper bound on `[s_lo, s_hi]`. -/
lemma iso_minimaxRadius_poly_ub {d : ℕ} (hd : 1 ≤ d) {α β n L s_hi s : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hαβ : α + β < 1)
    (hn : 0 < n) (hL : 0 < L) (hX_gt1 : 1 < n * L ^ 2) (hs0 : 0 < s) (hs_le : s ≤ s_hi) :
    (minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s)) ^ 2 ≤
      cUp α β * (rpow 9 s_hi + 2) * L ^ 2 * rpow (n * L ^ 2) (-(4 * s / (4 * s + (d : ℝ)))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have ha0 : isoSeq d hd 0 = 1 := isoSeq_zero d hd
  have hamono : Monotone (isoSeq d hd) := isoSeq_mono d hd
  have hatop : Tendsto (isoSeq d hd) atTop atTop := isoSeq_tendsto d hd
  have ha_pos : ∀ j, 0 < isoSeq d hd j := fun j =>
    lt_of_lt_of_le zero_lt_one (by rw [← isoSeq_zero d hd]; exact isoSeq_mono d hd (Nat.zero_le j))
  have hcUp_pos : 0 < cUp α β := lt_trans zero_lt_one (one_lt_cUp hα0 hα1 hβ0 hβ1)
  let X : ℝ := n * L ^ 2
  have hX_pos : 0 < X := mul_pos hn (sq_pos_of_pos hL)
  let D : ℕ := Nat.ceil (rpow X (2 * (d : ℝ) / (4 * s + (d : ℝ))))
  have hD_ge : rpow X (2 * (d : ℝ) / (4 * s + (d : ℝ))) ≤ (D : ℝ) := Nat.le_ceil _
  have hXpow_ge1 : (1 : ℝ) ≤ rpow X (2 * (d : ℝ) / (4 * s + (d : ℝ))) := by
    calc (1 : ℝ) = rpow 1 (2 * (d : ℝ) / (4 * s + (d : ℝ))) := (one_rpow _).symm
      _ ≤ rpow X (2 * (d : ℝ) / (4 * s + (d : ℝ))) := rpow_le_rpow zero_lt_one hX_gt1.le (by
        positivity)
  have hD_ge1 : 1 ≤ D := by exact_mod_cast hXpow_ge1.trans hD_ge
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_ge1
  have hD_le2 : (D : ℝ) ≤ 2 * rpow X (2 * (d : ℝ) / (4 * s + (d : ℝ))) := by
    have hlt : (D : ℝ) < rpow X (2 * (d : ℝ) / (4 * s + (d : ℝ))) + 1 :=
      Nat.ceil_lt_add_one (rpow_nonneg hX_pos (2 * (d : ℝ) / (4 * s + (d : ℝ))))
    linarith
  have ha_low : (1 / 9 : ℝ) * rpow (D : ℝ) (2 / (d : ℝ)) ≤ isoSeq d hd D :=
    (isoSeq_sandwich hd hD_ge1).1.trans (hamono (Nat.sub_le D 1))
  have hterm1 : L ^ 2 * rpow (isoSeq d hd D) (-s) ≤
    rpow 9 s_hi * L ^ 2 * rpow X (-(4 * s / (4 * s + (d : ℝ)))) := by
    have h19_pos : (0 : ℝ) < (1 / 9 : ℝ) * rpow (D : ℝ) (2 / (d : ℝ)) :=
      mul_pos (by norm_num) (rpow_pos hD_pos _)
    have h1 : rpow (isoSeq d hd D) (-s) ≤ rpow ((1 / 9 : ℝ) * rpow (D : ℝ) (2 / (d : ℝ))) (-s) := by
      rw [rpow_neg (ha_pos D), rpow_neg h19_pos]
      exact inv_anti₀ (rpow_pos h19_pos s) (rpow_le_rpow h19_pos ha_low hs0.le)
    rw [mul_rpow (by norm_num) (rpow_pos hD_pos _), rpow_mul hD_pos] at h1
    have h9s : rpow (1 / 9 : ℝ) (-s) ≤ rpow 9 s_hi := by
      rw [one_div, rpow_neg (inv_pos.mpr (by norm_num)), rpow_of_pos (inv_pos.mpr (by norm_num)),
        rlog_inv (by norm_num),
        mul_neg, rexp_neg, inv_inv, ← rpow_of_pos (by norm_num)]
      exact rpow_le_rpow_of_exponent_le (by norm_num) hs_le
    have hDs : rpow (D : ℝ) (2 / (d : ℝ) * -s) ≤ rpow X (-(4 * s / (4 * s + (d : ℝ)))) := by
      have h2 : rpow (D : ℝ) (-(2 * s / (d : ℝ))) ≤
        rpow (rpow X (2 * (d : ℝ) / (4 * s + (d : ℝ)))) (-(2 * s / (d : ℝ))) := by
        rw [rpow_neg hD_pos, rpow_neg (rpow_pos hX_pos _)]
        exact inv_anti₀ (rpow_pos (rpow_pos hX_pos _) _)
          (rpow_le_rpow (rpow_pos hX_pos _) hD_ge (by positivity))
      rw [rpow_mul hX_pos] at h2
      have heq : 2 * (d : ℝ) / (4 * s + (d : ℝ)) * -(2 * s / (d : ℝ)) =
        -(4 * s / (4 * s + (d : ℝ))) := by
        field_simp [hd_pos.ne']; ring
      have heq2 : 2 / (d : ℝ) * -s = -(2 * s / (d : ℝ)) := by ring
      rwa [heq2, ← heq]
    calc L ^ 2 * rpow (isoSeq d hd D) (-s)
        ≤ L ^ 2 * (rpow 9 s_hi * rpow X (-(4 * s / (4 * s + (d : ℝ))))) :=
          mul_le_mul_of_nonneg_left
            (h1.trans (mul_le_mul h9s hDs (rpow_nonneg hD_pos _) (rpow_nonneg (by
            norm_num) _))) (sq_nonneg L)
      _ = rpow 9 s_hi * L ^ 2 * rpow X (-(4 * s / (4 * s + (d : ℝ)))) := by ring
  have hterm2 : Real.sqrt (D : ℝ) / n ≤ 2 * L ^ 2 * rpow X (-(4 * s / (4 * s + (d : ℝ)))) := by
    have hsq : Real.sqrt (D : ℝ) ≤ 2 * rpow X ((d : ℝ) / (4 * s + (d : ℝ))) := by
      have h1 := Real.sqrt_le_sqrt hD_le2
      rw [Real.sqrt_mul (by norm_num), ← rpow_half_eq_sqrt (rpow_pos hX_pos _), rpow_mul hX_pos,
        show 2 * (d : ℝ) / (4 * s + (d : ℝ)) * (1 / 2) = (d : ℝ) / (4 * s + (d : ℝ)) by ring] at h1
      have hs2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      exact h1.trans (mul_le_mul_of_nonneg_right hs2 (rpow_nonneg hX_pos _))
    have hdiv_eq : rpow X ((d : ℝ) / (4 * s + (d : ℝ))) / n =
      L ^ 2 * rpow X (-(4 * s / (4 * s + (d : ℝ)))) := by
      have h1 : rpow X ((d : ℝ) / (4 * s + (d : ℝ))) = X * rpow X (-(4 * s / (4 * s + (d : ℝ)))) :=
        by
        conv_rhs => lhs; rw [← rpow_one hX_pos]
        rw [← rpow_add hX_pos]; congr 1
        field_simp [(by linarith : 4 * s + (d : ℝ) ≠ 0)]; ring
      rw [h1]; dsimp only [X]; field_simp [hn.ne']
    calc Real.sqrt (D : ℝ) / n ≤ (2 * rpow X ((d : ℝ) / (4 * s + (d : ℝ)))) / n :=
      div_le_div_of_nonneg_right hsq hn.le
      _ = 2 * (rpow X ((d : ℝ) / (4 * s + (d : ℝ))) / n) := by ring
      _ = 2 * L ^ 2 * rpow X (-(4 * s / (4 * s + (d : ℝ)))) := by rw [hdiv_eq]; ring
  have hub := (nonAdaptive_minimax_exact hn hL hα0 hα1 hβ0 hβ1 hαβ hs0 ha0 hamono hatop).2.2
  have hpr := nonAdaptProxy_le_at hn (L := L) (isoSeq d hd) ha_pos s D hD_ge1
  calc (minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s)) ^ 2
      ≤ cUp α β * (L ^ 2 * rpow (isoSeq d hd D) (-s) + Real.sqrt (D : ℝ) / n) :=
        hub.trans (mul_le_mul_of_nonneg_left hpr hcUp_pos.le)
    _ ≤ cUp α β * ((rpow 9 s_hi + 2) * L ^ 2 * rpow X (-(4 * s / (4 * s + (d : ℝ))))) :=
        mul_le_mul_of_nonneg_left (by linarith) hcUp_pos.le
    _ = cUp α β * (rpow 9 s_hi + 2) * L ^ 2 * rpow X (-(4 * s / (4 * s + (d : ℝ)))) := by ring

/-- Helper for L7.4(3): given `m ≥ 1` whose `rlog (isoSeq d hd (2^m - 1))` falls between `Φ s_hi`
and `Φ (s_hi - η)`,
IVT produces `sm ∈ [s_hi - η, s_hi]` in `activeSet` with `blockExponent ≤ C2 * C^{(4 s_hi +
d)/s_hi}`. -/
lemma compact_shell_witness {d : ℕ} (hd : 1 ≤ d) {α β n L s_lo s_hi C C1 C2 η : ℝ}
    (hn : 0 < n) (hL : 0 < L) (hs_lo : 0 < s_lo) (hs_lt : s_lo < s_hi)
    (hC_ge1 : 1 ≤ C) (hC1_gt1 : 1 < C1) (hη_pos : 0 < η)
    (hsub_Icc : Icc (s_hi - η) s_hi ⊆ Icc s_lo s_hi)
    (_hy_pos : 0 < rlog (n * L ^ 2)) (hlogy_pos : 0 < rlog (rlog (n * L ^ 2)))
    (hC_lt_ly : C < rlog (rlog (n * L ^ 2)))
    (hη_eq : η = s_hi / rlog (rlog (n * L ^ 2)))
    (hC2_eq : C2 =
      rpow (5 * (d : ℝ)) ((d : ℝ) / 2) * rpow C1 (2 + (d : ℝ) / (2 * s_lo)) *
      rexp (2 * (d : ℝ) / s_lo))
    (hmr_ub : ∀ s ∈ Icc s_lo s_hi,
      (minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s)) ^ 2 ≤
        C1 * L ^ 2 * rpow (n * L ^ 2) (-(4 * s / (4 * s + (d : ℝ)))))
    {m : ℕ} (hm1 : 1 ≤ m)
    (hloga_lo : (4 / (4 * s_hi + (d : ℝ))) * rlog (n * L ^ 2) - rlog (C1 * C ^ 2) / s_hi ≤
      rlog (isoSeq d hd (2 ^ m - 1)))
    (hloga_hi : rlog (isoSeq d hd (2 ^ m - 1)) ≤
      (4 / (4 * (s_hi - η) + (d : ℝ))) * rlog (n * L ^ 2) - rlog (C1 * C ^ 2) / (s_hi - η)) :
    let ρ : ℝ → ℝ := fun s => C * minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s)
    ∃ s ∈ Icc s_lo s_hi,
      s ∈ activeSet L (fun s j => rpow (isoSeq d hd j) s) (Icc s_lo s_hi) (isoBlockR m) ρ ∧
      blockExponent n (isoBlockR m).card (ρ s) ≤ C2 * rpow C ((4 * s_hi + (d : ℝ)) / s_hi) := by
  intro ρ
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hs_hi : 0 < s_hi := lt_trans hs_lo hs_lt
  have hX_pos : 0 < n * L ^ 2 := mul_pos hn (sq_pos_of_pos hL)
  have ha0 : isoSeq d hd 0 = 1 := isoSeq_zero d hd
  have hamono : Monotone (isoSeq d hd) := isoSeq_mono d hd
  have ha_pos : ∀ j, 0 < isoSeq d hd j :=
    fun j => lt_of_lt_of_le zero_lt_one (ha0 ▸ hamono (Nat.zero_le j))
  have ha_pos_m : 0 < isoSeq d hd (2 ^ m - 1) := ha_pos _
  have hsand := isoSeq_sandwich hd (Nat.one_le_pow m 2 (by norm_num))
  let X : ℝ := n * L ^ 2
  let y : ℝ := rlog X
  let Φ : ℝ → ℝ := fun s => (4 / (4 * s + (d : ℝ))) * y - rlog (C1 * C ^ 2) / s
  have hΦ_cont : ContinuousOn Φ (Icc (s_hi - η) s_hi) := by
    have h1 : ContinuousOn (fun s : ℝ => (4 / (4 * s + (d : ℝ))) * y) (Icc (s_hi - η) s_hi) :=
      (continuousOn_const.div
        ((continuous_const.mul continuous_id).add continuous_const).continuousOn
        (fun s hs => by
          change 4 * s + (d : ℝ) ≠ 0
          have := (hsub_Icc hs).1
          linarith)).mul continuousOn_const
    have h2 : ContinuousOn (fun s : ℝ => rlog (C1 * C ^ 2) / s) (Icc (s_hi - η) s_hi) :=
      continuousOn_const.div continuous_id.continuousOn (fun s hs => by
        have := (hsub_Icc hs).1
        linarith)
    exact h1.sub h2
  obtain ⟨sm, hsm_Icc, hsm_eq⟩ :=
    intermediate_value_Icc' (show s_hi - η ≤ s_hi by linarith) hΦ_cont ⟨hloga_lo, hloga_hi⟩
  have hsm_mem : sm ∈ Icc s_lo s_hi := hsub_Icc hsm_Icc
  have hsm_pos : 0 < sm := lt_of_lt_of_le hs_lo hsm_mem.1
  have hC1C_pos : 0 < C1 * C ^ 2 := mul_pos (by linarith) (sq_pos_of_pos (by linarith))
  have ha_sm_eq : rpow (isoSeq d hd (2 ^ m - 1)) sm =
      rpow X (4 * sm / (4 * sm + (d : ℝ))) / (C1 * C ^ 2) := by
    rw [rpow_of_pos ha_pos_m, ← hsm_eq]
    have hmul : sm * Φ sm = (4 * sm / (4 * sm + (d : ℝ))) * y - rlog (C1 * C ^ 2) := by
      dsimp only [Φ]; field_simp [hsm_pos.ne']
    rw [hmul, rexp_sub, rexp_rlog hC1C_pos, rpow_of_pos hX_pos]
  have hρsm_sq : (ρ sm) ^ 2 ≤ C1 * C ^ 2 * L ^ 2 * rpow X (-(4 * sm / (4 * sm + (d : ℝ)))) := by
    dsimp only [ρ]; rw [mul_pow]
    have h1 := mul_le_mul_of_nonneg_left (hmr_ub sm hsm_mem) (sq_nonneg C)
    linarith [show C ^ 2 * (C1 * L ^ 2 * rpow X (-(4 * sm / (4 * sm + (d : ℝ))))) =
        C1 * C ^ 2 * L ^ 2 * rpow X (-(4 * sm / (4 * sm + (d : ℝ)))) by ring]
  have hL2_am : C1 * C ^ 2 * L ^ 2 * rpow X (-(4 * sm / (4 * sm + (d : ℝ)))) =
      L ^ 2 * rpow (isoSeq d hd (2 ^ m - 1)) (-sm) := by
    rw [rpow_neg ha_pos_m, ha_sm_eq, inv_div, rpow_neg hX_pos]; ring
  refine ⟨sm, hsm_mem, ⟨hsm_mem, fun j hj => ?_⟩, ?_⟩
  · have hj_le := isoBlockR_le_max m hj
    have h1 : rpow (isoSeq d hd j) sm ≤ rpow (isoSeq d hd (2 ^ m - 1)) sm :=
      rpow_le_rpow (ha_pos j) (hamono hj_le) hsm_pos.le
    calc rpow (isoSeq d hd j) sm * (ρ sm) ^ 2
        ≤ rpow (isoSeq d hd (2 ^ m - 1)) sm * (L ^ 2 * rpow (isoSeq d hd (2 ^ m - 1)) (-sm)) :=
          mul_le_mul h1 (hρsm_sq.trans_eq hL2_am) (sq_nonneg _) (rpow_nonneg ha_pos_m _)
      _ = L ^ 2 * (rpow (isoSeq d hd (2 ^ m - 1)) sm * rpow (isoSeq d hd (2 ^ m - 1)) (-sm)) := by
        ring
      _ = L ^ 2 := by rw [← rpow_add ha_pos_m, add_neg_cancel, rpow_zero ha_pos_m, mul_one]
  · refine (min_le_left _ _).trans ?_
    have hK_eq : 2 * ((isoBlockR m).card : ℝ) = (2 : ℝ) ^ m := by
      rw [isoBlockR_card, ite_eq_right (by omega : m ≠ 0)]
      have : 2 * 2 ^ (m - 1) = 2 ^ m := by
        conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_comm]
      exact_mod_cast this
    rw [hK_eq]
    have h5d_pos : (0 : ℝ) < 5 * (d : ℝ) := mul_pos (by norm_num) hd_pos
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := pow_pos (by norm_num) m
    have h2m_ge : rpow (5 * (d : ℝ)) (-(d : ℝ) / 2) * rpow X (2 * (d : ℝ) / (4 * sm + (d : ℝ))) *
        rpow (C1 * C ^ 2) (-(d : ℝ) / (2 * sm)) ≤ (2 : ℝ) ^ m := by
      have h1 : isoSeq d hd (2 ^ m - 1) / (5 * (d : ℝ)) ≤ rpow ((2 : ℝ) ^ m) (2 / (d : ℝ)) := by
        rw [div_le_iff₀ h5d_pos, mul_comm]; simpa using hsand.2.1
      have h2 :=
        rpow_le_rpow (div_pos ha_pos_m h5d_pos) h1 (div_nonneg hd_pos.le (by
        norm_num : (0 : ℝ) ≤ 2))
      rw [rpow_mul h2m_pos, show 2 / (d : ℝ) * ((d : ℝ) / 2) = 1 by field_simp [hd_pos.ne'],
        rpow_one h2m_pos, div_rpow ha_pos_m h5d_pos] at h2
      have h3 : rpow (isoSeq d hd (2 ^ m - 1)) ((d : ℝ) / 2) =
          rpow X (2 * (d : ℝ) / (4 * sm + (d : ℝ))) * rpow (C1 * C ^ 2) (-(d : ℝ) / (2 * sm)) := by
        have ha_pow : rpow (isoSeq d hd (2 ^ m - 1)) ((d : ℝ) / 2) =
            rpow (rpow (isoSeq d hd (2 ^ m - 1)) sm) ((d : ℝ) / (2 * sm)) := by
          rw [rpow_mul ha_pos_m]; congr 1; field_simp [hsm_pos.ne']
        rw [ha_pow, ha_sm_eq, div_rpow (rpow_pos hX_pos _) hC1C_pos,
          rpow_mul hX_pos, div_eq_mul_inv, ← rpow_neg hC1C_pos]
        congr 1
        · congr 1; field_simp [hsm_pos.ne']; ring
        · congr 1; ring
      rw [h3, div_eq_mul_inv, ← rpow_neg h5d_pos] at h2
      linarith [show rpow (5 * (d : ℝ)) (-(d : ℝ) / 2) * rpow X (2 * (d : ℝ) / (4 * sm + (d : ℝ))) *
          rpow (C1 * C ^ 2) (-(d : ℝ) / (2 * sm)) =
          rpow X (2 * (d : ℝ) / (4 * sm + (d : ℝ))) * rpow (C1 * C ^ 2) (-(d : ℝ) / (2 * sm)) *
          rpow (5 * (d : ℝ)) (-((d : ℝ) / 2)) by rw [neg_div]; ring]
    have hnum_le : n ^ 2 * (ρ sm) ^ 4 ≤
      C1 ^ 2 * C ^ 4 * rpow X (2 * (d : ℝ) / (4 * sm + (d : ℝ))) := by
      have hsq := pow_le_pow_left₀ (sq_nonneg _) hρsm_sq 2
      have h1 := mul_le_mul_of_nonneg_left hsq (sq_nonneg n)
      have hX2 : n ^ 2 * (L ^ 2) ^ 2 = X ^ 2 := by dsimp only [X]; ring
      have hpowX : X ^ 2 * (rpow X (-(4 * sm / (4 * sm + (d : ℝ))))) ^ 2 =
          rpow X (2 * (d : ℝ) / (4 * sm + (d : ℝ))) := by
        rw [← rpow_two hX_pos, ← rpow_two (rpow_pos hX_pos _), rpow_mul hX_pos, ← rpow_add hX_pos]
        congr 1; field_simp [(by linarith : 4 * sm + (d : ℝ) ≠ 0)]; ring
      calc n ^ 2 * (ρ sm) ^ 4 = n ^ 2 * ((ρ sm) ^ 2) ^ 2 := by ring
        _ ≤ n ^ 2 * (C1 * C ^ 2 * L ^ 2 * rpow X (-(4 * sm / (4 * sm + (d : ℝ))))) ^ 2 := h1
        _ = C1 ^ 2 * C ^ 4 * (X ^ 2 * (rpow X (-(4 * sm / (4 * sm + (d : ℝ))))) ^ 2) := by
          rw [← hX2]; ring
        _ = C1 ^ 2 * C ^ 4 * rpow X (2 * (d : ℝ) / (4 * sm + (d : ℝ))) := by rw [hpowX]
    have hC_shift : rpow C ((d : ℝ) / sm - (d : ℝ) / s_hi) ≤ rexp (2 * (d : ℝ) / s_lo) := by
      rw [rpow_of_pos (by linarith)]
      apply rexp_mono
      have hlogy_ne : rlog y ≠ 0 := hlogy_pos.ne'
      have hdiff : (d : ℝ) / sm - (d : ℝ) / s_hi ≤ 2 * (d : ℝ) / (s_lo * rlog y) := by
        have heq : (d : ℝ) / sm - (d : ℝ) / s_hi = (d : ℝ) * (s_hi - sm) / (sm * s_hi) := by
          field_simp [hsm_pos.ne', hs_hi.ne']
        rw [heq]
        have h1 : s_hi - sm ≤ η := by linarith [hsm_Icc.1]
        have h2 : s_lo * s_hi ≤ sm * s_hi := mul_le_mul_of_nonneg_right hsm_mem.1 hs_hi.le
        calc (d : ℝ) * (s_hi - sm) / (sm * s_hi)
            ≤ (d : ℝ) * η / (s_lo * s_hi) := div_le_div₀ (mul_nonneg hd_pos.le hη_pos.le)
              (mul_le_mul_of_nonneg_left h1 hd_pos.le) (mul_pos hs_lo hs_hi) h2
          _ = (d : ℝ) / (s_lo * rlog y) := by
            rw [hη_eq]; dsimp only [y, X]; field_simp [hs_hi.ne', hs_lo.ne', hlogy_pos.ne']
          _ ≤ 2 * (d : ℝ) / (s_lo * rlog y) := by
              apply div_le_div_of_nonneg_right _ (mul_nonneg hs_lo.le hlogy_pos.le); linarith
      have hlogC : rlog C ≤ rlog y := (rlog_le_rlog (by linarith) hC_lt_ly.le).trans (by
        linarith [rlog_le_sub_one hlogy_pos])
      calc ((d : ℝ) / sm - (d : ℝ) / s_hi) * rlog C
          ≤ (2 * (d : ℝ) / (s_lo * rlog y)) * rlog y :=
            mul_le_mul hdiff hlogC (rlog_nonneg hC_ge1) (div_nonneg (mul_nonneg (by
              norm_num) hd_pos.le) (mul_nonneg hs_lo.le hlogy_pos.le))
        _ = 2 * (d : ℝ) / s_lo := by field_simp [hs_lo.ne', hlogy_ne]
    have hquot_le : (C1 ^ 2 * C ^ 4 * rpow X (2 * (d : ℝ) / (4 * sm + (d : ℝ)))) /
        (rpow (5 * (d : ℝ)) (-(d : ℝ) / 2) * rpow X (2 * (d : ℝ) / (4 * sm + (d : ℝ))) *
          rpow (C1 * C ^ 2) (-(d : ℝ) / (2 * sm))) ≤
        C2 * rpow C ((4 * s_hi + (d : ℝ)) / s_hi) := by
      have hX_ne : rpow X (2 * (d : ℝ) / (4 * sm + (d : ℝ))) ≠ 0 := (rpow_pos hX_pos _).ne'
      have hrew : (C1 ^ 2 * C ^ 4 * rpow X (2 * (d : ℝ) / (4 * sm + (d : ℝ)))) /
          (rpow (5 * (d : ℝ)) (-(d : ℝ) / 2) * rpow X (2 * (d : ℝ) / (4 * sm + (d : ℝ))) *
            rpow (C1 * C ^ 2) (-(d : ℝ) / (2 * sm))) =
          rpow (5 * (d : ℝ)) ((d : ℝ) / 2) * rpow C1 (2 + (d : ℝ) / (2 * sm)) *
            rpow C ((d : ℝ) / sm - (d : ℝ) / s_hi) * rpow C ((4 * s_hi + (d : ℝ)) / s_hi) := by
        have h5inv : (rpow (5 * (d : ℝ)) (-(d : ℝ) / 2))⁻¹ = rpow (5 * (d : ℝ)) ((d : ℝ) / 2) := by
          rw [neg_div, rpow_neg h5d_pos, inv_inv]
        have hCinv : (rpow (C1 * C ^ 2) (-(d : ℝ) / (2 * sm)))⁻¹ =
            rpow C1 ((d : ℝ) / (2 * sm)) * rpow C ((d : ℝ) / sm) := by
          rw [neg_div, rpow_neg hC1C_pos, inv_inv,
            mul_rpow (by linarith) (sq_pos_of_pos (by linarith)),
            ← rpow_two (by linarith : (0 : ℝ) < C), rpow_mul (by linarith)]
          congr 2; field_simp [hsm_pos.ne']
        have hC1_comb : C1 ^ 2 * rpow C1 ((d : ℝ) / (2 * sm)) = rpow C1 (2 + (d : ℝ) / (2 * sm)) :=
          by
          rw [← rpow_two (by linarith : 0 < C1), ← rpow_add (by linarith)]
        have hC_comb : C ^ 4 * rpow C ((d : ℝ) / sm) =
            rpow C ((d : ℝ) / sm - (d : ℝ) / s_hi) * rpow C ((4 * s_hi + (d : ℝ)) / s_hi) := by
          rw [← rpow_natCast (by linarith : 0 < C) 4, ← rpow_add (by linarith), ← rpow_add (by
            linarith)]
          congr 1; push_cast; field_simp [hs_hi.ne']; ring
        calc (C1 ^ 2 * C ^ 4 * rpow X (2 * (d : ℝ) / (4 * sm + (d : ℝ)))) /
              (rpow (5 * (d : ℝ)) (-(d : ℝ) / 2) * rpow X (2 * (d : ℝ) / (4 * sm + (d : ℝ))) *
                rpow (C1 * C ^ 2) (-(d : ℝ) / (2 * sm)))
            = (rpow (5 * (d : ℝ)) (-(d : ℝ) / 2))⁻¹ *
              (C1 ^ 2 * C ^ 4 * (rpow (C1 * C ^ 2) (-(d : ℝ) / (2 * sm)))⁻¹) := by
                field_simp [hX_ne, (rpow_pos h5d_pos _).ne', (rpow_pos hC1C_pos _).ne']
          _ = rpow (5 * (d : ℝ)) ((d : ℝ) / 2) *
            ((C1 ^ 2 * rpow C1 ((d : ℝ) / (2 * sm))) * (C ^ 4 * rpow C ((d : ℝ) / sm))) := by
                rw [h5inv, hCinv]; ring
          _ = rpow (5 * (d : ℝ)) ((d : ℝ) / 2) * rpow C1 (2 + (d : ℝ) / (2 * sm)) *
                rpow C ((d : ℝ) / sm - (d : ℝ) / s_hi) * rpow C ((4 * s_hi + (d : ℝ)) / s_hi) := by
                rw [hC1_comb, hC_comb]; ring
      rw [hrew, hC2_eq]
      have hC1_mono : rpow C1 (2 + (d : ℝ) / (2 * sm)) ≤ rpow C1 (2 + (d : ℝ) / (2 * s_lo)) :=
        rpow_le_rpow_of_exponent_le hC1_gt1.le
          (add_le_add le_rfl (div_le_div_of_nonneg_left hd_pos.le (by linarith) (by
          linarith [hsm_mem.1])))
      have h1 : rpow (5 * (d : ℝ)) ((d : ℝ) / 2) * rpow C1 (2 + (d : ℝ) / (2 * sm)) *
        rpow C ((d : ℝ) / sm - (d : ℝ) / s_hi) ≤
          rpow (5 * (d : ℝ)) ((d : ℝ) / 2) * rpow C1 (2 + (d : ℝ) / (2 * s_lo)) *
            rexp (2 * (d : ℝ) / s_lo) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hC1_mono (rpow_nonneg h5d_pos _)) hC_shift
          (rpow_nonneg (by
            linarith) _) (mul_nonneg (rpow_nonneg h5d_pos _) (rpow_nonneg (by linarith) _))
      exact mul_le_mul_of_nonneg_right h1 (rpow_nonneg (by linarith) _)
    have hden_pos : 0 <
      rpow (5 * (d : ℝ)) (-(d : ℝ) / 2) * rpow X (2 * (d : ℝ) / (4 * sm + (d : ℝ))) *
        rpow (C1 * C ^ 2) (-(d : ℝ) / (2 * sm)) :=
      mul_pos (mul_pos (rpow_pos h5d_pos _) (rpow_pos hX_pos _)) (rpow_pos hC1C_pos _)
    have hnum_nn : 0 ≤ C1 ^ 2 * C ^ 4 * rpow X (2 * (d : ℝ) / (4 * sm + (d : ℝ))) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (by linarith) 4)) (rpow_nonneg hX_pos _)
    exact (div_le_div₀ hnum_nn hnum_le hden_pos h2m_ge).trans hquot_le

/-- Helper for L7.4(3): lower bound on active shell count `|(Icc M_lo M_hi)| ≥ (d κ_gap / (8 log
2)) y^{3/4}`. -/
lemma compact_shell_count {d : ℕ} (hd : 1 ≤ d) {s_lo s_hi C1 C y : ℝ}
    (hs_lo : 0 < s_lo) (hs_lt : s_lo < s_hi) (hC1_gt1 : 1 < C1) (hC_ge1 : 1 ≤ C)
    (hy_ge_e2 : rexp 2 ≤ y) (hC_lt_ly : C < rlog y)
    (hlogy_ge_gap : 2 * s_hi / (s_hi - s_lo) ≤ rlog y)
    (hY1_B :
      let κ_gap : ℝ := 4 * s_hi / ((4 * s_hi + (d : ℝ)) ^ 2)
      let B_const : ℝ :=
        rlog 9 + max 0 (rlog (5 * (d : ℝ))) + 4 * rlog 2 / (d : ℝ) + (rlog C1 + 2) / s_lo + 4
      rpow (16 * B_const / κ_gap) 4 ≤ y) :
    let κ_gap : ℝ := 4 * s_hi / ((4 * s_hi + (d : ℝ)) ^ 2)
    let η : ℝ := s_hi / rlog y
    let Φ : ℝ → ℝ := fun s => (4 / (4 * s + (d : ℝ))) * y - rlog (C1 * C ^ 2) / s
    let M_lo : ℕ := max 1 (Nat.ceil ((d : ℝ) / (2 * rlog 2) * (Φ s_hi + rlog 9)))
    let M_hi : ℕ := Nat.floor ((d : ℝ) / (2 * rlog 2) * (Φ (s_hi - η) - max 0 (rlog (5 * (d : ℝ)))))
    ((d : ℝ) * κ_gap / (8 * rlog 2)) * rpow y (3 / 4) ≤ ((Finset.Icc M_lo M_hi).card : ℝ) := by
  intro κ_gap η Φ M_lo M_hi
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hs_hi : 0 < s_hi := lt_trans hs_lo hs_lt
  have hy_pos : 0 < y := lt_of_lt_of_le (rexp_pos 2) hy_ge_e2
  have hlogy_ge2 : 2 ≤ rlog y := by
    have := rlog_le_rlog (rexp_pos 2) hy_ge_e2; rwa [rlog_rexp] at this
  have hlogy_pos : 0 < rlog y := by linarith only [hlogy_ge2]
  have hη_pos : 0 < η := div_pos hs_hi hlogy_pos
  have hη_le_half : η ≤ (s_hi - s_lo) / 2 := by
    dsimp only [η]; rw [div_le_iff₀ hlogy_pos]
    have h1 := (div_le_iff₀ (sub_pos.mpr hs_lt)).mp hlogy_ge_gap
    linarith only [h1]
  have hs_eta_ge_lo : s_lo ≤ s_hi - η := by linarith only [hη_le_half, hs_lt]
  have hκ_pos : 0 < κ_gap :=
    div_pos (mul_pos (by norm_num) hs_hi) (sq_pos_of_pos (by linarith only [hs_hi, hd_pos]))
  let B_const : ℝ :=
    rlog 9 + max 0 (rlog (5 * (d : ℝ))) + 4 * rlog 2 / (d : ℝ) + (rlog C1 + 2) / s_lo + 4
  have hBc_pos : 0 < B_const := by
    have h1 : 0 ≤ rlog 9 := rlog_nonneg (by norm_num)
    have h2 : 0 ≤ max 0 (rlog (5 * (d : ℝ))) := le_max_left _ _
    have h3 : 0 ≤ 4 * rlog 2 / (d : ℝ) :=
      div_nonneg (mul_nonneg (by norm_num) rlog_two_pos.le) hd_pos.le
    have h4 : 0 ≤ (rlog C1 + 2) / s_lo := div_nonneg (by linarith only [rlog_pos hC1_gt1]) hs_lo.le
    dsimp only [B_const]; linarith only [h1, h2, h3, h4]
  have hC1C_ge1 : 1 ≤ C1 * C ^ 2 :=
    le_trans hC1_gt1.le (le_mul_of_one_le_right (by linarith only [hC1_gt1]) (one_le_pow₀ hC_ge1))
  have hlog_C1C : 0 ≤ rlog (C1 * C ^ 2) := rlog_nonneg hC1C_ge1
  have hlog_C1C_le : rlog (C1 * C ^ 2) ≤ rlog C1 + 2 * rlog (rlog y) := by
    rw [rlog_mul (by
      linarith only [hC1_gt1]) (sq_pos_of_pos (by linarith only [hC_ge1])), rlog_pow (by
      linarith only [hC_ge1]) 2]
    push_cast; linarith only [rlog_le_rlog (by linarith only [hC_ge1] : (0 : ℝ) < C) hC_lt_ly.le]
  have hy14 : 1 ≤ rpow y (1 / 4) := by
    calc (1 : ℝ) = rpow 1 (1 / 4) := (one_rpow _).symm
      _ ≤ rpow y (1 / 4) := rpow_le_rpow zero_lt_one (by
        linarith only [hy_ge_e2, one_le_rexp (by norm_num : (0 : ℝ) ≤ 2)]) (by norm_num)
  have hll_le : rlog (rlog y) ≤ 2 * rpow y (1 / 4) := by
    have hly_y : rlog y ≤ 4 * rpow y (1 / 4) := rlog_le_mul_rpow hy_pos (by norm_num)
    have h1 := rlog_le_sub_one (div_pos hlogy_pos (by norm_num : (0 : ℝ) < 2))
    rw [rlog_div hlogy_pos (by norm_num)] at h1
    linarith only [h1, hly_y, rlog_two_lt_one]
  have hY1_B' : 16 * B_const / κ_gap ≤ rpow y (1 / 4) := by
    have hpos : 0 < 16 * B_const / κ_gap := div_pos (mul_pos (by norm_num) hBc_pos) hκ_pos
    have h2 := rpow_le_rpow (rpow_pos hpos 4) hY1_B (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rwa [rpow_mul hpos, show (4 : ℝ) * (1 / 4) = 1 by ring, rpow_one hpos] at h2
  have hly_2 : rlog y ≤ 2 * rpow y (1 / 4) := by
    have h1 := rlog_le_sub_one (div_pos (rpow_pos hy_pos (1 / 4)) (rexp_pos 1))
    rw [rlog_div (rpow_pos hy_pos (1 / 4)) (rexp_pos 1), rlog_rpow hy_pos, rlog_rexp] at h1
    have h2 : rpow y (1 / 4) / rexp 1 ≤ rpow y (1 / 4) / 2 :=
      div_le_div_of_nonneg_left (rpow_nonneg hy_pos (1 / 4)) (by norm_num) two_lt_rexp_one.le
    linarith only [h1, h2]
  have hy_div_ly : (1 / 2 : ℝ) * rpow y (3 / 4) ≤ y / rlog y := by
    rw [le_div_iff₀ hlogy_pos]
    have hprod : rpow y (3 / 4) * rpow y (1 / 4) = y := by
      rw [← rpow_add hy_pos, show (3 / 4 : ℝ) + 1 / 4 = 1 by ring, rpow_one hy_pos]
    have hmul :=
      mul_le_mul_of_nonneg_left hly_2 (mul_nonneg (by
      norm_num : (0 : ℝ) ≤ 1 / 2) (rpow_nonneg hy_pos (3 / 4)))
    have hr : 1 / 2 * rpow y (3 / 4) * (2 * rpow y (1 / 4)) = rpow y (3 / 4) * rpow y (1 / 4) := by
      ring
    linarith only [hmul, hr, hprod]
  have hgap : κ_gap * (y / rlog y) ≤
    Φ (s_hi - η) - Φ s_hi + (rlog C1 + 2 * rlog (rlog y)) / s_lo := by
    have hdiff1 : κ_gap * (y / rlog y) ≤
      (4 / (4 * (s_hi - η) + (d : ℝ)) - 4 / (4 * s_hi + (d : ℝ))) * y := by
      have hden1 : 0 < 4 * (s_hi - η) + (d : ℝ) := by linarith only [hs_eta_ge_lo, hs_lo, hd_pos]
      have hden2 : 0 < 4 * s_hi + (d : ℝ) := by linarith only [hs_hi, hd_pos]
      have heq : 4 / (4 * (s_hi - η) + (d : ℝ)) - 4 / (4 * s_hi + (d : ℝ)) =
          16 * η / ((4 * (s_hi - η) + (d : ℝ)) * (4 * s_hi + (d : ℝ))) := by
        field_simp [hden1.ne', hden2.ne']; ring
      rw [heq]
      have hle_den : (4 * (s_hi - η) + (d : ℝ)) * (4 * s_hi + (d : ℝ)) ≤
        (4 * s_hi + (d : ℝ)) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith only [hη_pos]) hden2.le
      have hge : 16 * η / (4 * s_hi + (d : ℝ)) ^ 2 ≤
          16 * η / ((4 * (s_hi - η) + (d : ℝ)) * (4 * s_hi + (d : ℝ))) :=
        div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hη_pos.le) (mul_pos hden1 hden2) hle_den
      have hrew : 16 * η / (4 * s_hi + (d : ℝ)) ^ 2 * y = 4 * (κ_gap * (y / rlog y)) := by
        dsimp only [κ_gap, η]; field_simp [hlogy_pos.ne', hden2.ne']; ring
      have hmul := mul_le_mul_of_nonneg_right hge hy_pos.le
      have hpos_k : 0 < κ_gap * (y / rlog y) := mul_pos hκ_pos (div_pos hy_pos hlogy_pos)
      linarith only [hmul, hrew, hpos_k]
    have hdiff2 : rlog (C1 * C ^ 2) / (s_hi - η) - rlog (C1 * C ^ 2) / s_hi ≤
        (rlog C1 + 2 * rlog (rlog y)) / s_lo := by
      have h1 : rlog (C1 * C ^ 2) / (s_hi - η) - rlog (C1 * C ^ 2) / s_hi ≤
        rlog (C1 * C ^ 2) / (s_hi - η) := by
        linarith only [div_nonneg hlog_C1C hs_hi.le]
      have h2 : rlog (C1 * C ^ 2) / (s_hi - η) ≤ (rlog C1 + 2 * rlog (rlog y)) / s_lo :=
        div_le_div₀ (by
          linarith only [rlog_nonneg hC1_gt1.le, rlog_nonneg (by
          linarith only [hlogy_ge2] : 1 ≤ rlog y)]) hlog_C1C_le hs_lo hs_eta_ge_lo
      linarith only [h1, h2]
    dsimp only [Φ]; linarith only [hdiff1, hdiff2]
  have hd2log_pos : 0 < (d : ℝ) / (2 * rlog 2) :=
    div_pos hd_pos (mul_pos (by norm_num) rlog_two_pos)
  have hsum_B : rlog 9 + max 0 (rlog (5 * (d : ℝ))) + 4 * rlog 2 / (d : ℝ) +
      (rlog C1 + 2 * rlog (rlog y)) / s_lo ≤ 2 * B_const * rpow y (1 / 4) := by
    have hC1_nn : 0 ≤ rlog C1 := rlog_nonneg hC1_gt1.le
    have hnum_in : rlog C1 + 2 * rlog (rlog y) ≤ (rlog C1 + 2) * (2 * rpow y (1 / 4)) := by
      have h1 : rlog C1 ≤ rlog C1 * (2 * rpow y (1 / 4)) := le_mul_of_one_le_right hC1_nn (by
        linarith only [hy14])
      have hr : (rlog C1 + 2) * (2 * rpow y (1 / 4)) =
        rlog C1 * (2 * rpow y (1 / 4)) + 2 * (2 * rpow y (1 / 4)) := by ring
      linarith only [h1, hll_le, hr]
    have hnum : (rlog C1 + 2 * rlog (rlog y)) / s_lo ≤
      ((rlog C1 + 2) / s_lo) * (2 * rpow y (1 / 4)) := by
      have hd1 := div_le_div_of_nonneg_right hnum_in hs_lo.le
      have hr : (rlog C1 + 2) * (2 * rpow y (1 / 4)) / s_lo =
        ((rlog C1 + 2) / s_lo) * (2 * rpow y (1 / 4)) := by ring
      linarith only [hd1, hr]
    have hnn : 0 ≤ rlog 9 + max 0 (rlog (5 * (d : ℝ))) + 4 * rlog 2 / (d : ℝ) :=
      add_nonneg (add_nonneg (rlog_nonneg (by norm_num)) (le_max_left _ _))
        (div_nonneg (mul_nonneg (by norm_num) rlog_two_pos.le) hd_pos.le)
    have hrest : rlog 9 + max 0 (rlog (5 * (d : ℝ))) + 4 * rlog 2 / (d : ℝ) ≤
        (rlog 9 + max 0 (rlog (5 * (d : ℝ))) + 4 * rlog 2 / (d : ℝ)) * (2 * rpow y (1 / 4)) :=
      le_mul_of_one_le_right hnn (by linarith only [hy14])
    dsimp only [B_const]
    have hr : 2 *
      (rlog 9 + max 0 (rlog (5 * (d : ℝ))) + 4 * rlog 2 / (d : ℝ) + (rlog C1 + 2) / s_lo + 4) *
      rpow y (1 / 4) =
        (rlog 9 + max 0 (rlog (5 * (d : ℝ))) + 4 * rlog 2 / (d : ℝ)) * (2 * rpow y (1 / 4)) +
        ((rlog C1 + 2) / s_lo) * (2 * rpow y (1 / 4)) + 8 * rpow y (1 / 4) := by ring
    linarith only [hrest, hnum, hr, rpow_nonneg hy_pos (1 / 4)]
  have h2B_le : 2 * B_const * rpow y (1 / 4) ≤ (1 / 2) * κ_gap * (y / rlog y) := by
    have h1 : 2 * B_const * rpow y (1 / 4) ≤ (1 / 8) * κ_gap * rpow y (1 / 2) := by
      have hmul := (div_le_iff₀ hκ_pos).mp hY1_B'
      have hsq : rpow y (1 / 4) * rpow y (1 / 4) = rpow y (1 / 2) := by
        rw [← rpow_add hy_pos]; congr 1; norm_num
      have hstep := mul_le_mul_of_nonneg_right hmul (rpow_nonneg hy_pos (1 / 4))
      have hrew : rpow y (1 / 4) * κ_gap * rpow y (1 / 4) = κ_gap * rpow y (1 / 2) := by
        rw [← hsq]; ring
      linarith only [hstep, hrew]
    have h3 : rpow y (1 / 2) ≤ rpow y (3 / 4) :=
      rpow_le_rpow_of_exponent_le (by
        linarith only [hy_ge_e2, one_le_rexp (by norm_num : (0 : ℝ) ≤ 2)]) (by norm_num)
    have h4 : (1 / 8) * κ_gap * rpow y (1 / 2) ≤ (1 / 4) * κ_gap * rpow y (3 / 4) := by
      have h3a :=
        mul_le_mul_of_nonneg_left h3 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8) hκ_pos.le)
      have hnn : 0 ≤ κ_gap * rpow y (3 / 4) := mul_nonneg hκ_pos.le (rpow_nonneg hy_pos (3 / 4))
      linarith only [h3a, hnn]
    have h5 : (1 / 4) * κ_gap * rpow y (3 / 4) ≤ (1 / 2) * κ_gap * (y / rlog y) := by
      have h5a :=
        mul_le_mul_of_nonneg_left hy_div_ly (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hκ_pos.le)
      have hrew : 1 / 2 * κ_gap * (1 / 2 * rpow y (3 / 4)) = 1 / 4 * κ_gap * rpow y (3 / 4) := by
        ring
      linarith only [h5a, hrew]
    exact h1.trans (h4.trans h5)
  have hgap_net : (1 / 2) * κ_gap * (y / rlog y) ≤
      (Φ (s_hi - η) - max 0 (rlog (5 * (d : ℝ)))) - (Φ s_hi + rlog 9) - 4 * rlog 2 / (d : ℝ) := by
    linarith only [hgap, hsum_B, h2B_le]
  have hΦ_hi_pos : 0 ≤ Φ s_hi + rlog 9 := by
    have h1 : rlog (C1 * C ^ 2) / s_hi ≤ (rlog C1 + 2 * rlog (rlog y)) / s_lo :=
      div_le_div₀ (by
        linarith only [rlog_nonneg hC1_gt1.le, rlog_nonneg (by
        linarith only [hlogy_ge2] : 1 ≤ rlog y)]) hlog_C1C_le hs_lo hs_lt.le
    have hnn_pre : 0 ≤ rlog 9 + max 0 (rlog (5 * (d : ℝ))) + 4 * rlog 2 / (d : ℝ) :=
      add_nonneg (add_nonneg (rlog_nonneg (by norm_num)) (le_max_left _ _))
        (div_nonneg (mul_nonneg (by norm_num) rlog_two_pos.le) hd_pos.le)
    have h2 : (rlog C1 + 2 * rlog (rlog y)) / s_lo ≤ 2 * B_const * rpow y (1 / 4) := by
      linarith only [hsum_B, hnn_pre]
    have hκ_le : κ_gap ≤ 4 / (4 * s_hi + (d : ℝ)) := by
      dsimp only [κ_gap]
      rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith only [hs_hi, hd_pos])) (by
        linarith only [hs_hi, hd_pos])]
      have hmul :=
        mul_le_mul_of_nonneg_left (show 4 * s_hi ≤ 4 * s_hi + (d : ℝ) by linarith only [hd_pos])
        (by linarith only [hs_hi, hd_pos] : 0 ≤ 4 * s_hi + (d : ℝ))
      have hr1 : (4 * s_hi + (d : ℝ)) ^ 2 = (4 * s_hi + (d : ℝ)) * (4 * s_hi + (d : ℝ)) := by ring
      have hr2 : 4 * s_hi * (4 * s_hi + (d : ℝ)) = (4 * s_hi + (d : ℝ)) * (4 * s_hi) := by ring
      have hsq_nn : 0 ≤ (4 * s_hi + (d : ℝ)) ^ 2 := sq_nonneg _
      linarith only [hmul, hr1, hr2, hsq_nn]
    have hyl : y / rlog y ≤ y := by
      rw [div_le_iff₀ hlogy_pos]; exact le_mul_of_one_le_right hy_pos.le (by
        linarith only [hlogy_ge2])
    have h3 : (1 / 2) * κ_gap * (y / rlog y) ≤ (4 / (4 * s_hi + (d : ℝ))) * y := by
      have ha : (1 / 2) * κ_gap * (y / rlog y) ≤ κ_gap * y :=
        mul_le_mul (by linarith only [hκ_pos]) hyl (div_nonneg hy_pos.le hlogy_pos.le) hκ_pos.le
      exact ha.trans (mul_le_mul_of_nonneg_right hκ_le hy_pos.le)
    have hlog9 : 0 ≤ rlog 9 := rlog_nonneg (by norm_num)
    dsimp only [Φ]; linarith only [h1, h2, h2B_le, h3, hlog9]
  have hMlo_le : (M_lo : ℝ) ≤ (d : ℝ) / (2 * rlog 2) * (Φ s_hi + rlog 9) + 1 := by
    dsimp only [M_lo]; rw [Nat.cast_max, Nat.cast_one]
    have hnn := mul_nonneg hd2log_pos.le hΦ_hi_pos
    refine max_le (by linarith only [hnn]) ?_
    exact (Nat.ceil_lt_add_one hnn).le
  have hMhi_ge : (d : ℝ) / (2 * rlog 2) * (Φ (s_hi - η) - max 0 (rlog (5 * (d : ℝ)))) - 1 ≤
    (M_hi : ℝ) := by
    have hfl :=
      Nat.lt_floor_add_one ((d : ℝ) / (2 * rlog 2) * (Φ (s_hi - η) - max 0 (rlog (5 * (d : ℝ)))));
      linarith only [hfl]
  have hdiff_M : ((d : ℝ) * κ_gap / (8 * rlog 2)) * rpow y (3 / 4) ≤ (M_hi : ℝ) + 1 - (M_lo : ℝ) :=
    by
    have h1 : (d : ℝ) / (2 * rlog 2) * ((1 / 2) * κ_gap * (y / rlog y)) ≤
        (d : ℝ) / (2 * rlog 2) *
          ((Φ (s_hi - η) - max 0 (rlog (5 * (d : ℝ)))) - (Φ s_hi + rlog 9) -
          4 * rlog 2 / (d : ℝ)) :=
      mul_le_mul_of_nonneg_left hgap_net hd2log_pos.le
    have hcancel : (d : ℝ) / (2 * rlog 2) * (4 * rlog 2 / (d : ℝ)) = 2 := by
      field_simp [hd_pos.ne', rlog_two_pos.ne']; ring
    have h4 : ((d : ℝ) * κ_gap / (8 * rlog 2)) * rpow y (3 / 4) ≤
        (d : ℝ) / (2 * rlog 2) * ((1 / 2) * κ_gap * (y / rlog y)) := by
      have heq : ((d : ℝ) * κ_gap / (8 * rlog 2)) * rpow y (3 / 4) =
          (d : ℝ) / (2 * rlog 2) * ((1 / 2) * κ_gap * ((1 / 2) * rpow y (3 / 4))) := by ring
      rw [heq];
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy_div_ly (mul_nonneg (by
        norm_num) hκ_pos.le)) hd2log_pos.le
    have h5 : (d : ℝ) / (2 * rlog 2) *
      ((Φ (s_hi - η) - max 0 (rlog (5 * (d : ℝ)))) - (Φ s_hi + rlog 9) - 4 * rlog 2 / (d : ℝ)) =
        (d : ℝ) / (2 * rlog 2) * (Φ (s_hi - η) - max 0 (rlog (5 * (d : ℝ)))) -
        (d : ℝ) / (2 * rlog 2) * (Φ s_hi + rlog 9) - 2 := by
      rw [mul_sub, mul_sub, hcancel]
    linarith only [h1, h4, h5, hMlo_le, hMhi_ge]
  have hM_le : M_lo ≤ M_hi + 1 := by
    have hnn_l : 0 ≤ ((d : ℝ) * κ_gap / (8 * rlog 2)) * rpow y (3 / 4) :=
      mul_nonneg (div_nonneg (mul_nonneg hd_pos.le hκ_pos.le) (mul_nonneg (by
        norm_num) rlog_two_pos.le)) (rpow_nonneg hy_pos _)
    have : (M_lo : ℝ) ≤ (M_hi : ℝ) + 1 := by linarith only [hnn_l, hdiff_M]
    exact_mod_cast this
  rw [Nat.card_Icc, Nat.cast_sub hM_le, Nat.cast_add, Nat.cast_one]; linarith only [hdiff_M]

/-- **Lemma L7.4 (Part 3): Sharp compact-interval lower bound on `[s_lo, s_hi]` via IVT + Kraft
necessity.** -/
lemma compact_interval_lower {d : ℕ} (hd : 1 ≤ d) {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hαβ : α + β < 1)
    (s_lo s_hi : ℝ) (hs_lo : 0 < s_lo) (hs_lt : s_lo < s_hi) :
    ∃ (c_comp N1 : ℝ), 0 < c_comp ∧ rexp 2 ≤ N1 ∧
      ∀ (n L : ℝ), 0 < n → 0 < L → N1 ≤ n * L ^ 2 →
        ∀ (cn : ℝ → ℝ) (C : ℝ), (∀ s ∈ Icc s_lo s_hi, 0 < cn s ∧ cn s ≤ C) →
          Achievable n L α β (fun s j => rpow (isoSeq d hd j) s) (Icc s_lo s_hi)
            (fun s => cn s * minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s)) →
          c_comp * rpow (rlog (rlog (n * L ^ 2))) (s_hi / (4 * s_hi + (d : ℝ))) ≤ C := by
  classical
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hC0 : 0 < leCamC0 α β := leCamC0_pos hαβ
  have hδ : 0 < leCamDelta α β := leCamDelta_pos hαβ
  have hcUp1 : 1 < cUp α β := one_lt_cUp hα0 hα1 hβ0 hβ1
  have ha0 : isoSeq d hd 0 = 1 := isoSeq_zero d hd
  have hamono : Monotone (isoSeq d hd) := isoSeq_mono d hd
  have hatop : Tendsto (isoSeq d hd) atTop atTop := isoSeq_tendsto d hd
  have ha1 : ∀ j, 1 ≤ isoSeq d hd j := fun j => ha0 ▸ hamono (Nat.zero_le j)
  have ha_pos : ∀ j, 0 < isoSeq d hd j := fun j => lt_of_lt_of_le zero_lt_one (ha1 j)
  have hs_hi : 0 < s_hi := lt_trans hs_lo hs_lt
  let C1 : ℝ := cUp α β * (rpow 9 s_hi + 2)
  have hC1_gt1 : 1 < C1 := by
    have h9 : 1 ≤ rpow 9 s_hi := by
      calc (1 : ℝ) = rpow 1 s_hi := (one_rpow s_hi).symm
        _ ≤ rpow 9 s_hi := rpow_le_rpow zero_lt_one (by norm_num) hs_hi.le
    dsimp only [C1]; exact lt_of_lt_of_le hcUp1 (le_mul_of_one_le_right (by linarith) (by linarith))
  let C2 : ℝ :=
    rpow (5 * (d : ℝ)) ((d : ℝ) / 2) * rpow C1 (2 + (d : ℝ) / (2 * s_lo)) *
    rexp (2 * (d : ℝ) / s_lo)
  have hC2_gt1 : 1 < C2 := by
    have h5d : 1 ≤ rpow (5 * (d : ℝ)) ((d : ℝ) / 2) := by
      calc (1 : ℝ) = rpow 1 ((d : ℝ) / 2) := (one_rpow _).symm
        _ ≤ rpow (5 * (d : ℝ)) ((d : ℝ) / 2) := rpow_le_rpow zero_lt_one (by
          linarith [show (1 : ℝ) ≤ (d : ℝ) by exact_mod_cast hd]) (by positivity)
    have hC1p : 1 < rpow C1 (2 + (d : ℝ) / (2 * s_lo)) := by
      rw [← one_rpow (2 + (d : ℝ) / (2 * s_lo))]
      exact rpow_lt_rpow zero_lt_one hC1_gt1 (by positivity)
    have he1 : 1 < rexp (2 * (d : ℝ) / s_lo) := one_lt_rexp (by positivity)
    have h12 : 1 < rpow (5 * (d : ℝ)) ((d : ℝ) / 2) * rpow C1 (2 + (d : ℝ) / (2 * s_lo)) :=
      lt_of_lt_of_le hC1p (le_mul_of_one_le_left (by linarith) h5d)
    dsimp only [C2]; exact lt_of_lt_of_le h12 (le_mul_of_one_le_right (by linarith) he1.le)
  let c_comp : ℝ := rpow (1 / (2 * C2)) (s_hi / (4 * s_hi + (d : ℝ)))
  have hc_comp_pos : 0 < c_comp := rpow_pos (div_pos zero_lt_one (by linarith)) _
  have hc_comp_lt1 : c_comp < 1 := by
    rw [← one_rpow (s_hi / (4 * s_hi + (d : ℝ)))]
    exact rpow_lt_rpow (div_pos zero_lt_one (by linarith)) (by
      rw [div_lt_one (by linarith)]; linarith) (by positivity)
  -- Width factor for `Φ(s_hi - η) - Φ(s_hi)`:
  let κ_gap : ℝ := 4 * s_hi / ((4 * s_hi + (d : ℝ)) ^ 2)
  have hκ_pos : 0 < κ_gap := by positivity
  let B_const : ℝ :=
    rlog 9 + max 0 (rlog (5 * (d : ℝ))) + 4 * rlog 2 / (d : ℝ) + (rlog C1 + 2) / s_lo + 4
  have hBc_pos : 0 < B_const := by
    have h1 : 0 ≤ rlog 9 := rlog_nonneg (by norm_num)
    have h2 : 0 ≤ max 0 (rlog (5 * (d : ℝ))) := le_max_left _ _
    have h3 : 0 ≤ 4 * rlog 2 / (d : ℝ) :=
      div_nonneg (mul_nonneg (by norm_num) rlog_two_pos.le) hd_pos.le
    have h4 : 0 ≤ (rlog C1 + 2) / s_lo := div_nonneg (by linarith [rlog_pos hC1_gt1]) hs_lo.le
    dsimp only [B_const]; linarith
  let Y1 : ℝ := max (rexp (max 2 (2 * s_hi / (s_hi - s_lo))))
    (max (rpow (16 * B_const / κ_gap) 4)
      (max (rpow (16 * rlog 2 / ((d : ℝ) * κ_gap) * (1 + 2 * leCamC0 α β)) 8)
        (rpow (16 * rlog 2 / ((d : ℝ) * κ_gap)) 4)))
  refine ⟨c_comp, rexp Y1, hc_comp_pos,
    rexp_mono (le_trans (by linarith [add_one_le_rexp (2 : ℝ)] : (2 : ℝ) ≤ rexp 2)
    ((rexp_mono (le_max_left 2 _)).trans (le_max_left _ _))), ?_⟩
  intro n L hn hL hX_ge cn C hcn hach
  let X : ℝ := n * L ^ 2
  let y : ℝ := rlog X
  have hy_ge : Y1 ≤ y := by
    have h1 := rlog_le_rlog (rexp_pos Y1) hX_ge; rwa [rlog_rexp] at h1
  have hy_ge_e2 : rexp 2 ≤ y := ((rexp_mono (le_max_left 2 _)).trans (le_max_left _ _)).trans hy_ge
  have hy_pos : 0 < y := lt_of_lt_of_le (rexp_pos 2) hy_ge_e2
  have hX_gt1 : 1 < X := by
    dsimp only [X]; rw [← rexp_rlog (mul_pos hn (sq_pos_of_pos hL))]; exact one_lt_rexp hy_pos
  have hlogy_ge2 : 2 ≤ rlog y := by
    have := rlog_le_rlog (rexp_pos 2) hy_ge_e2; rwa [rlog_rexp] at this
  have hlogy_pos : 0 < rlog y := by linarith
  -- Prove `1 ≤ C` from achievability at `s = s_hi`
  have hC_ge1 : 1 ≤ C := by
    have hmr_pos : 0 < minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s_hi) := by
      have hlb := (nonAdaptive_minimax_exact hn hL hα0 hα1 hβ0 hβ1 hαβ hs_hi ha0 hamono hatop).2.1
      have hpr_pos : 0 < nonAdaptProxy n L (isoSeq d hd) s_hi := by
        unfold nonAdaptProxy; refine lt_min (sq_pos_of_pos hL) ?_
        refine lt_of_lt_of_le (div_pos zero_lt_one hn) (le_ciInf fun k => ?_)
        have h1 : (1 : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) := by
          rw [Real.one_le_sqrt]; exact_mod_cast Nat.succ_pos k
        linarith [div_le_div_of_nonneg_right h1 hn.le,
          mul_nonneg (sq_nonneg L) (rpow_nonneg (ha_pos (k + 1)) (-s_hi))]
      by_contra hle; push Not at hle
      have h0 : minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s_hi) = 0 :=
        le_antisymm hle (minimaxRadius_nonneg _ _ _ _ _)
      rw [h0, zero_pow (by norm_num)] at hlb
      have := mul_pos (cLow_pos hαβ) hpr_pos; linarith
    have hach_hi : Achievable n L α β (fun _ : Unit => fun j => rpow (isoSeq d hd j) s_hi) Set.univ
        (fun _ => cn s_hi * minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s_hi)) := by
      rcases hach with ⟨ψ, hψ, hI, hII⟩
      exact ⟨ψ, hψ, hI, fun _ _ θ hθ => hII s_hi ⟨hs_lt.le, le_rfl⟩ θ hθ⟩
    have hle :=
      minimaxRadius_le_of_achievable (mul_pos (hcn s_hi ⟨hs_lt.le, le_rfl⟩).1 hmr_pos) hach_hi
    have h1 : 1 ≤ cn s_hi := by nlinarith
    exact h1.trans (hcn s_hi ⟨hs_lt.le, le_rfl⟩).2
  by_contra hC_lt; push Not at hC_lt
  have hC_lt_ly : C < rlog y := by
    have hexp : s_hi / (4 * s_hi + (d : ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h1 : rpow (rlog y) (s_hi / (4 * s_hi + (d : ℝ))) ≤ rlog y :=
      (rpow_le_rpow_of_exponent_le (by linarith) hexp).trans_eq (rpow_one hlogy_pos)
    calc C < c_comp * rpow (rlog y) (s_hi / (4 * s_hi + (d : ℝ))) := hC_lt
      _ ≤ c_comp * rlog y := mul_le_mul_of_nonneg_left h1 hc_comp_pos.le
      _ < 1 * rlog y := mul_lt_mul_of_pos_right hc_comp_lt1 hlogy_pos
      _ = rlog y := one_mul _
  -- Uniform non-adaptive upper bound `(minimaxRadius s)² ≤ C1 * L² * X^{-4s/(4s+d)}` for all `s ∈
  -- [s_lo, s_hi]`
  have hmr_ub : ∀ s ∈ Icc s_lo s_hi,
      (minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s)) ^ 2 ≤
        C1 * L ^ 2 * rpow X (-(4 * s / (4 * s + (d : ℝ)))) := fun s hs =>
    iso_minimaxRadius_poly_ub hd hα0 hα1 hβ0 hβ1 hαβ hn hL hX_gt1 (lt_of_lt_of_le hs_lo hs.1) hs.2
  -- Set `η = s_hi / rlog y`, verify `[s_hi - η, s_hi] ⊆ [s_lo, s_hi]`, and define `Φ(s)`
  let η : ℝ := s_hi / rlog y
  have hη_pos : 0 < η := div_pos hs_hi hlogy_pos
  have hlogy_ge_gap : 2 * s_hi / (s_hi - s_lo) ≤ rlog y := by
    have h1 : rexp (max 2 (2 * s_hi / (s_hi - s_lo))) ≤ y := (le_max_left _ _).trans hy_ge
    have h2 := rlog_le_rlog (rexp_pos _) h1; rw [rlog_rexp] at h2
    exact (le_max_right _ _).trans h2
  have hη_le_half : η ≤ (s_hi - s_lo) / 2 := by
    dsimp only [η]; rw [div_le_iff₀ hlogy_pos]
    have h1 := (div_le_iff₀ (sub_pos.mpr hs_lt)).mp hlogy_ge_gap
    linarith
  have hsub_Icc : Icc (s_hi - η) s_hi ⊆ Icc s_lo s_hi := fun s hs => ⟨by linarith [hs.1], hs.2⟩
  have hs_eta_ge : s_hi / 2 ≤ s_hi - η := by
    have : η ≤ s_hi / 2 := by
      dsimp only [η]; rw [div_le_iff₀ hlogy_pos]
      have hmul := mul_le_mul_of_nonneg_left hlogy_ge2 (by linarith : 0 ≤ s_hi / 2)
      linarith
    linarith
  let Φ : ℝ → ℝ := fun s => (4 / (4 * s + (d : ℝ))) * y - rlog (C1 * C ^ 2) / s
  let M_lo : ℕ := max 1 (Nat.ceil ((d : ℝ) / (2 * rlog 2) * (Φ s_hi + rlog 9)))
  let M_hi : ℕ := Nat.floor ((d : ℝ) / (2 * rlog 2) * (Φ (s_hi - η) - max 0 (rlog (5 * (d : ℝ)))))
  let Shells : Finset ℕ := Finset.Icc M_lo M_hi
  have h2logd_pos : 0 < 2 * rlog 2 / (d : ℝ) := div_pos (mul_pos (by norm_num) rlog_two_pos) hd_pos
  have hcard_ge : ((d : ℝ) * κ_gap / (8 * rlog 2)) * rpow y (3 / 4) ≤ (Shells.card : ℝ) :=
    compact_shell_count hd hs_lo hs_lt hC1_gt1 hC_ge1 hy_ge_e2 hC_lt_ly hlogy_ge_gap
      (((le_max_left _ _).trans (le_max_right _ _)).trans hy_ge)
  -- Apply `compact_shell_witness` to EVERY `m ∈ Shells`!
  let ρ : ℝ → ℝ := fun s => C * minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s)
  have hach_C : Achievable n L α β (fun s j => rpow (isoSeq d hd j) s) (Icc s_lo s_hi) ρ :=
    hach.mono_radius fun s hs => ⟨mul_nonneg (hcn s hs).1.le (minimaxRadius_nonneg _ _ _ _ _),
      mul_le_mul_of_nonneg_right (hcn s hs).2 (minimaxRadius_nonneg _ _ _ _ _)⟩
  have hρ_pos : ∀ s ∈ Icc s_lo s_hi, 0 < ρ s := fun s hs => by
    have hs0 : 0 < s := lt_of_lt_of_le hs_lo hs.1
    have hlb := (nonAdaptive_minimax_exact hn hL hα0 hα1 hβ0 hβ1 hαβ hs0 ha0 hamono hatop).2.1
    have hpr_pos : 0 < nonAdaptProxy n L (isoSeq d hd) s := by
      unfold nonAdaptProxy; refine lt_min (sq_pos_of_pos hL) ?_
      refine lt_of_lt_of_le (div_pos zero_lt_one hn) (le_ciInf fun k => ?_)
      have h1 : (1 : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) := by
        rw [Real.one_le_sqrt]; exact_mod_cast Nat.succ_pos k
      linarith only [div_le_div_of_nonneg_right h1 hn.le,
        mul_nonneg (sq_nonneg L) (rpow_nonneg (ha_pos (k + 1)) (-s))]
    have hmr_pos : 0 < minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s) := by
      by_contra hle; push Not at hle
      have h0 : minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s) = 0 :=
        le_antisymm hle (minimaxRadius_nonneg _ _ _ _ _)
      rw [h0, zero_pow (by norm_num)] at hlb
      have hpos := mul_pos (cLow_pos hαβ) hpr_pos; linarith only [hlb, hpos]
    exact mul_pos (by linarith only [hC_ge1]) hmr_pos
  have hshell_ok : ∀ m ∈ Shells, ∃ s ∈ Icc s_lo s_hi,
      s ∈ activeSet L (fun s j => rpow (isoSeq d hd j) s) (Icc s_lo s_hi) (isoBlockR m) ρ ∧
      blockExponent n (isoBlockR m).card (ρ s) ≤ C2 * rpow C ((4 * s_hi + (d : ℝ)) / s_hi) := by
    intro m hm
    have hm_lo : M_lo ≤ m := (Finset.mem_Icc.mp hm).1
    have hm_hi : m ≤ M_hi := (Finset.mem_Icc.mp hm).2
    have hm1 : 1 ≤ m := le_trans (le_max_left _ _) hm_lo
    have hsand := isoSeq_sandwich hd (Nat.one_le_pow m 2 (by norm_num))
    have ha_pos_m : 0 < isoSeq d hd (2 ^ m - 1) := ha_pos _
    have hloga_lo : Φ s_hi ≤ rlog (isoSeq d hd (2 ^ m - 1)) := by
      have h1 : (d : ℝ) / (2 * rlog 2) * (Φ s_hi + rlog 9) ≤ (m : ℝ) := by
        have hceil : (d : ℝ) / (2 * rlog 2) * (Φ s_hi + rlog 9) ≤
          (Nat.ceil ((d : ℝ) / (2 * rlog 2) * (Φ s_hi + rlog 9)) : ℝ) := Nat.le_ceil _
        have hmax : (Nat.ceil ((d : ℝ) / (2 * rlog 2) * (Φ s_hi + rlog 9)) : ℝ) ≤ (M_lo : ℝ) := by
          exact_mod_cast le_max_right 1 _
        exact hceil.trans (hmax.trans (by exact_mod_cast hm_lo))
      have h2 : Φ s_hi + rlog 9 ≤ (2 * rlog 2 / (d : ℝ)) * (m : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left h1 h2logd_pos.le
        have hcancel : (2 * rlog 2 / (d : ℝ)) * ((d : ℝ) / (2 * rlog 2) * (Φ s_hi + rlog 9)) =
          Φ s_hi + rlog 9 := by
          field_simp [hd_pos.ne', rlog_two_pos.ne']
        linarith only [hmul, hcancel]
      have h3 := rlog_le_rlog (mul_pos (by norm_num) (rpow_pos (by positivity) _)) hsand.1
      rw [rlog_mul (by norm_num) (rpow_pos (by positivity) _), one_div, rlog_inv (by norm_num),
        rlog_rpow (by positivity), Nat.cast_pow, Nat.cast_ofNat, rlog_pow (by norm_num) m] at h3
      have hrew : 2 / (d : ℝ) * ((m : ℝ) * rlog 2) = 2 * rlog 2 / (d : ℝ) * (m : ℝ) := by ring
      linarith only [h2, h3, hrew]
    have hloga_hi : rlog (isoSeq d hd (2 ^ m - 1)) ≤ Φ (s_hi - η) := by
      have h1 : (m : ℝ) ≤ (d : ℝ) / (2 * rlog 2) * (Φ (s_hi - η) - max 0 (rlog (5 * (d : ℝ)))) :=
        (by exact_mod_cast hm_hi : (m : ℝ) ≤ (M_hi : ℝ)).trans (Nat.floor_le (by
          by_contra hneg; push Not at hneg
          have hM0 : M_hi = 0 := Nat.floor_eq_zero.mpr (by linarith only [hneg])
          omega))
      have h2 : (2 * rlog 2 / (d : ℝ)) * (m : ℝ) ≤ Φ (s_hi - η) - max 0 (rlog (5 * (d : ℝ))) := by
        have hmul := mul_le_mul_of_nonneg_left h1 h2logd_pos.le
        have hcancel : (2 * rlog 2 / (d : ℝ)) *
          ((d : ℝ) / (2 * rlog 2) * (Φ (s_hi - η) - max 0 (rlog (5 * (d : ℝ))))) =
            Φ (s_hi - η) - max 0 (rlog (5 * (d : ℝ))) := by
          field_simp [hd_pos.ne', rlog_two_pos.ne']
        linarith only [hmul, hcancel]
      have h3 := rlog_le_rlog ha_pos_m hsand.2.1
      rw [rlog_mul (mul_pos (by norm_num) hd_pos) (rpow_pos (by positivity) _), rlog_rpow (by
        positivity),
        Nat.cast_pow, Nat.cast_ofNat, rlog_pow (by norm_num) m] at h3
      have hrew : 2 / (d : ℝ) * ((m : ℝ) * rlog 2) = 2 * rlog 2 / (d : ℝ) * (m : ℝ) := by ring
      linarith only [h2, h3, le_max_right 0 (rlog (5 * (d : ℝ))), hrew]
    exact compact_shell_witness hd hn hL hs_lo hs_lt hC_ge1 hC1_gt1 hη_pos hsub_Icc hy_pos hlogy_pos
      hC_lt_ly rfl rfl hmr_ub hm1 hloga_lo hloga_hi
  -- Apply Kraft necessity over `Shells` to get contradiction!
  have hkraft := (isotropic_kraft_duality hn hL hα0 hβ0 hαβ ha0 hamono hatop
    (fun s (hs : s ∈ Icc s_lo s_hi) => lt_of_lt_of_le hs_lo hs.1) hρ_pos).1 hach_C
  let E := C2 * rpow C ((4 * s_hi + (d : ℝ)) / s_hi)
  have hE_pos : 0 < E := mul_pos (by
    linarith only [hC2_gt1]) (rpow_pos (by linarith only [hC_ge1]) _)
  have hterm_ge : ∀ m ∈ Shells, ENNReal.ofReal (rexp E - 1)⁻¹ ≤
      kraftTerm (kraftScale n L (fun s j =>
        rpow (isoSeq d hd j) s) (Icc s_lo s_hi) (isoBlockR m) ρ) := by
    intro m hm
    obtain ⟨sm, _, hact, hub⟩ := hshell_ok m hm
    have hsc_le :
      kraftScale n L (fun s j => rpow (isoSeq d hd j) s) (Icc s_lo s_hi) (isoBlockR m) ρ ≤
        ENNReal.ofReal E := (biInf_le _ hact).trans (ENNReal.ofReal_le_ofReal hub)
    have hkt := kraftTerm_antitone hsc_le
    rwa [kraftTerm_ofReal hE_pos] at hkt
  have hcard_le : ENNReal.ofReal ((Shells.card : ℝ) * (rexp E - 1)⁻¹) ≤
    ENNReal.ofReal (leCamC0 α β) := by
    calc ENNReal.ofReal ((Shells.card : ℝ) * (rexp E - 1)⁻¹)
        = ∑ _m ∈ Shells, ENNReal.ofReal (rexp E - 1)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ∑ m ∈ Shells,
        kraftTerm (kraftScale n L (fun s j =>
        rpow (isoSeq d hd j) s) (Icc s_lo s_hi) (isoBlockR m) ρ) :=
          Finset.sum_le_sum hterm_ge
      _ ≤ ENNReal.ofReal (leCamC0 α β) := (sum_le_tsum Shells).trans hkraft
  have hreal := (ENNReal.ofReal_le_ofReal_iff hC0.le).mp hcard_le
  have hexp_ge : 1 + (Shells.card : ℝ) / leCamC0 α β ≤ rexp E := by
    have hpos : 0 < rexp E - 1 := by linarith only [one_lt_rexp hE_pos]
    have h1 : (Shells.card : ℝ) ≤ leCamC0 α β * (rexp E - 1) := by
      have := mul_le_mul_of_nonneg_right hreal hpos.le
      rwa [mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one] at this
    have h2 := (div_le_iff₀ hC0).mpr (by
      linarith only [h1] : (Shells.card : ℝ) ≤ (rexp E - 1) * leCamC0 α β)
    linarith only [h2]
  have hy12_le : rpow y (1 / 2) ≤ 1 + (Shells.card : ℝ) / leCamC0 α β := by
    have hbase_pos : 0 < 16 * rlog 2 / ((d : ℝ) * κ_gap) * (1 + 2 * leCamC0 α β) :=
      mul_pos (div_pos (mul_pos (by norm_num) rlog_two_pos) (mul_pos hd_pos hκ_pos)) (by
        linarith only [hC0])
    have hY1_C0 : 16 * rlog 2 / ((d : ℝ) * κ_gap) * (1 + 2 * leCamC0 α β) ≤ rpow y (1 / 8) := by
      have h1 : rpow (16 * rlog 2 / ((d : ℝ) * κ_gap) * (1 + 2 * leCamC0 α β)) 8 ≤ y :=
        (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hy_ge
      have h2 := rpow_le_rpow (rpow_pos hbase_pos 8) h1 (by norm_num : (0 : ℝ) ≤ 1 / 8)
      rwa [rpow_mul hbase_pos, show (8 : ℝ) * (1 / 8) = 1 by ring, rpow_one hbase_pos] at h2
    have hdiv : rpow y (1 / 2) ≤
      (((d : ℝ) * κ_gap / (8 * rlog 2)) * rpow y (3 / 4)) / leCamC0 α β := by
      rw [le_div_iff₀ hC0]
      have h1 : 8 * rlog 2 / ((d : ℝ) * κ_gap) * leCamC0 α β ≤ rpow y (1 / 4) := by
        have hy18_le : rpow y (1 / 8) ≤ rpow y (1 / 4) :=
          rpow_le_rpow_of_exponent_le (by
            linarith only [hy_ge_e2, one_le_rexp (by norm_num : (0 : ℝ) ≤ 2)]) (by norm_num)
        have hsub : 8 * rlog 2 / ((d : ℝ) * κ_gap) * leCamC0 α β ≤
            16 * rlog 2 / ((d : ℝ) * κ_gap) * (1 + 2 * leCamC0 α β) := by
          have hr_pos : 0 < rlog 2 / ((d : ℝ) * κ_gap) :=
            div_pos rlog_two_pos (mul_pos hd_pos hκ_pos)
          have h1' : 8 * leCamC0 α β ≤ 16 * (1 + 2 * leCamC0 α β) := by linarith only [hC0]
          have h2' := mul_le_mul_of_nonneg_left h1' hr_pos.le
          have hr1 : rlog 2 / ((d : ℝ) * κ_gap) * (8 * leCamC0 α β) =
            8 * rlog 2 / ((d : ℝ) * κ_gap) * leCamC0 α β := by ring
          have hr2 : rlog 2 / ((d : ℝ) * κ_gap) * (16 * (1 + 2 * leCamC0 α β)) =
            16 * rlog 2 / ((d : ℝ) * κ_gap) * (1 + 2 * leCamC0 α β) := by ring
          linarith only [h2', hr1, hr2]
        exact hsub.trans (hY1_C0.trans hy18_le)
      have hprod : rpow y (1 / 2) * rpow y (1 / 4) = rpow y (3 / 4) := by
        rw [← rpow_add hy_pos]; congr 1; norm_num
      have hmul := mul_le_mul_of_nonneg_left h1
        (mul_nonneg (div_nonneg (mul_nonneg hd_pos.le hκ_pos.le) (mul_nonneg (by
          norm_num : (0 : ℝ) ≤ 8) rlog_two_pos.le)) (rpow_nonneg hy_pos (1 / 2)))
      have hcancel : (d : ℝ) * κ_gap / (8 * rlog 2) * rpow y (1 / 2) *
        (8 * rlog 2 / ((d : ℝ) * κ_gap) * leCamC0 α β) =
          rpow y (1 / 2) * leCamC0 α β := by field_simp [hd_pos.ne', hκ_pos.ne', rlog_two_pos.ne']
      have hrhs : (d : ℝ) * κ_gap / (8 * rlog 2) * rpow y (1 / 2) * rpow y (1 / 4) =
          (d : ℝ) * κ_gap / (8 * rlog 2) * rpow y (3 / 4) := by rw [mul_assoc, hprod]
      linarith only [hmul, hcancel, hrhs]
    linarith only [hdiv, div_le_div_of_nonneg_right hcard_ge hC0.le]
  have hE_ge : (1 / 2 : ℝ) * rlog y ≤ E := by
    have h1 := rlog_le_rlog (rpow_pos hy_pos (1 / 2)) (hy12_le.trans hexp_ge)
    rwa [rlog_rpow hy_pos, rlog_rexp] at h1
  have hE_lt : E < (1 / 2 : ℝ) * rlog y := by
    have h12C2 : 0 < 1 / (2 * C2) := div_pos zero_lt_one (by linarith only [hC2_gt1])
    have h1 := rpow_lt_rpow (by linarith only [hC_ge1] : (0 : ℝ) < C) hC_lt
      (div_pos (by linarith only [hs_hi, hd_pos] : 0 < 4 * s_hi + (d : ℝ)) hs_hi)
    rw [mul_rpow hc_comp_pos (rpow_pos hlogy_pos _)] at h1
    dsimp only [c_comp] at h1
    rw [rpow_mul h12C2, rpow_mul hlogy_pos,
      show s_hi / (4 * s_hi + (d : ℝ)) * ((4 * s_hi + (d : ℝ)) / s_hi) =
        1 by field_simp [hs_hi.ne', (by linarith only [hs_hi, hd_pos] : 4 * s_hi + (d : ℝ) ≠ 0)],
      rpow_one h12C2, rpow_one hlogy_pos] at h1
    have hmul := mul_lt_mul_of_pos_left h1 (by linarith only [hC2_gt1] : 0 < C2)
    have hrew : C2 * (1 / (2 * C2) * rlog y) = (1 / 2 : ℝ) * rlog y := by
      field_simp [(by linarith only [hC2_gt1] : C2 ≠ 0)]
    dsimp only [E]; linarith only [hmul, hrew]
  linarith only [hE_ge, hE_lt]

/-- **Lemma L7.4 (Pareto Frontier & Sharp Lower Bounds on `(0, ∞)` and `[s_-, s_+]`).** -/
theorem pareto_frontier_and_lower_bounds {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hαβ : α + β < 1) :
    (∃ C_unif : ℝ, 1 < C_unif ∧
      ∀ (d : ℕ) (hd : 1 ≤ d) (n L s0 : ℝ), 0 < n → 0 < L → 0 < s0 →
        AchievableDet n L α β (fun s j => rpow (isoSeq d hd j) s) {s : ℝ | 0 < s}
          (fun s => (if s = s0 then Real.sqrt (cUp (α / 2) β / cLow α β) + 1
                     else C_unif * rpow (1 + rlog (1 + max 0 (rlog (n * L ^ 2)))) (1 / 4)) *
            minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s))) ∧
    (∀ {d : ℕ} (hd : 1 ≤ d),
      (∃ N0 : ℝ, rexp 2 ≤ N0 ∧
        ∀ (n L : ℝ), 0 < n → 0 < L → N0 ≤ n * L ^ 2 →
          ∀ (cn : ℝ → ℝ) (C : ℝ), (∀ s : ℝ, 0 < s → 0 < cn s ∧ cn s ≤ C) →
            Achievable n L α β (fun s j => rpow (isoSeq d hd j) s) {s : ℝ | 0 < s}
              (fun s => cn s * minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s)) →
            rpow (1 / (16 * (cUp α β) ^ 2)) (1 / 4) * rpow (rlog (rlog (n * L ^ 2))) (1 / 4) ≤ C) ∧
      (∀ (s_lo s_hi : ℝ), 0 < s_lo → s_lo < s_hi →
        ∃ (c_comp N1 : ℝ), 0 < c_comp ∧ rexp 2 ≤ N1 ∧
          ∀ (n L : ℝ), 0 < n → 0 < L → N1 ≤ n * L ^ 2 →
            ∀ (cn : ℝ → ℝ) (C : ℝ), (∀ s ∈ Icc s_lo s_hi, 0 < cn s ∧ cn s ≤ C) →
              Achievable n L α β (fun s j => rpow (isoSeq d hd j) s) (Icc s_lo s_hi)
                (fun s => cn s * minimaxRadius n L α β (fun j => rpow (isoSeq d hd j) s)) →
              c_comp * rpow (rlog (rlog (n * L ^ 2))) (s_hi / (4 * s_hi + (d : ℝ))) ≤ C)) :=
  ⟨pareto_frontier_pointwise hα0 hα1 hβ0 hβ1 hαβ,
   fun hd => ⟨noncompact_worstcase_lower hd hα0 hα1 hβ0 hβ1 hαβ,
     fun s_lo s_hi hs_lo hs_lt =>
       compact_interval_lower hd hα0 hα1 hβ0 hβ1 hαβ s_lo s_hi hs_lo hs_lt⟩⟩

end IsotropicNoncompact

/-!
=============================================================================
SECTION 8: ANISOTROPIC SOBOLEV RESOLUTION & GROWING-d PHASE TRANSITION (L8 / THM 4)
=============================================================================
-/

section AnisotropicAndGrowingD

/-! ### Section 8.0: 1D Dyadic Blocks, Product Blocks & Elementary Helpers -/

lemma finset_prod_rpow {ι : Type*} (F : Finset ι) {a : ℝ} (ha : 0 < a) (f : ι → ℝ) :
    (∏ r ∈ F, rpow a (f r)) = rpow a (∑ r ∈ F, f r) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [rpow_zero ha]
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, rpow_add ha]

lemma nat_choose_le_two_pow (n k : ℕ) : n.choose k ≤ 2 ^ n := by
  by_cases hkn : k ≤ n
  · calc n.choose k
        ≤ ∑ i ∈ Finset.range (n + 1), n.choose i :=
          Finset.single_le_sum (fun _ _ =>
            Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn))
      _ = 2 ^ n := Nat.sum_range_choose n
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _

/-- 1D dyadic frequency shell `J_0 = {0}`, `J_m = {k ∈ ℤ | 2^{m-1} ≤ |k| < 2^m}` (`m ≥ 1`). -/
def dyadicJ (m : ℕ) : Finset ℤ :=
  if m = 0 then {0}
  else Finset.Icc (-(2 ^ m - 1 : ℤ)) (-(2 ^ (m - 1) : ℤ)) ∪ Finset.Ico (2 ^ (m - 1) : ℤ) (2 ^ m : ℤ)

/-- 1D dyadic testing window `C_0 = {0}`, `C_m = {k ∈ ℤ | |k| < 2^{m+1}}` (`m ≥ 1`). -/
def dyadicC (m : ℕ) : Finset ℤ :=
  if m = 0 then {0}
  else Finset.Icc (-(2 ^ (m + 1) - 1 : ℤ)) (2 ^ (m + 1) - 1 : ℤ)

/-- 1D dyadic shell spectral cap `b_0 = 1`, `b_m = 1 + (2^m - 1)²` (`m ≥ 1`). -/
noncomputable def dyadicB (m : ℕ) : ℝ :=
  if m = 0 then 1 else 1 + ((2 ^ m - 1 : ℕ) : ℝ) ^ 2

lemma mem_dyadicJ_zero (k : ℤ) : k ∈ dyadicJ 0 ↔ k = 0 := by
  simp [dyadicJ]

lemma mem_dyadicJ_pos {m : ℕ} (hm : 1 ≤ m) (k : ℤ) :
    k ∈ dyadicJ m ↔ 2 ^ (m - 1) ≤ k.natAbs ∧ k.natAbs < 2 ^ m := by
  have hm0 : m ≠ 0 := by omega
  simp only [dyadicJ, ite_eq_right hm0, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ico]
  have h2pos : (1 : ℕ) ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
  have h2eq : 2 ^ m = 2 * 2 ^ (m - 1) := by
    calc 2 ^ m = 2 ^ ((m - 1) + 1) := by congr 1; omega
      _ = 2 * 2 ^ (m - 1) := pow_succ' 2 (m - 1)
  have hc1 : ((2 ^ (m - 1) : ℕ) : ℤ) = (2 : ℤ) ^ (m - 1) := by push_cast; rfl
  have hc2 : ((2 ^ m : ℕ) : ℤ) = (2 : ℤ) ^ m := by push_cast; rfl
  omega

lemma card_dyadicJ (m : ℕ) : (dyadicJ m).card = 2 ^ m := by
  by_cases hm : m = 0
  · subst hm; simp [dyadicJ]
  · have hm1 : 1 ≤ m := by omega
    simp only [dyadicJ, ite_eq_right hm]
    have h2pos : (1 : ℤ) ≤ (2 : ℤ) ^ (m - 1) := by exact_mod_cast (Nat.one_le_two_pow (n := m - 1))
    have h2eq : (2 : ℤ) ^ m = 2 * (2 : ℤ) ^ (m - 1) := by
      have : 2 ^ m = 2 * 2 ^ (m - 1) := by conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
      exact_mod_cast this
    have hdisj : Disjoint (Finset.Icc (-(2 ^ m - 1 : ℤ)) (-(2 ^ (m - 1) : ℤ)))
        (Finset.Ico (2 ^ (m - 1) : ℤ) (2 ^ m : ℤ)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      rw [Finset.mem_Icc] at hk1; rw [Finset.mem_Ico] at hk2; omega
    rw [Finset.card_union_of_disjoint hdisj, Int.card_Icc, Int.card_Ico]
    have hpow_eq : (2 ^ m : ℕ) = 2 * 2 ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    zify
    have hc1 : ((-(2 ^ (m - 1) : ℤ) + 1 - -(2 ^ m - 1 : ℤ)).toNat : ℤ) = (2 : ℤ) ^ (m - 1) := by
      omega
    have hc2 : (((2 ^ m : ℤ) - (2 ^ (m - 1) : ℤ)).toNat : ℤ) = (2 : ℤ) ^ (m - 1) := by omega
    rw [hc1, hc2]; omega

lemma dyadicJ_nonempty (m : ℕ) : (dyadicJ m).Nonempty :=
  Finset.card_pos.mp (by rw [card_dyadicJ]; exact Nat.pos_of_ne_zero (by positivity))

lemma dyadicJ_pairwise_disjoint : Pairwise (Function.onFun Disjoint dyadicJ) := by
  intro m₁ m₂ hne
  change Disjoint (dyadicJ m₁) (dyadicJ m₂)
  rw [Finset.disjoint_left]
  intro k hk1 hk2
  by_cases h1 : m₁ = 0
  · subst h1
    have hk0 : k = 0 := (mem_dyadicJ_zero k).mp hk1
    have h2 : 1 ≤ m₂ := by omega
    have hk2' := (mem_dyadicJ_pos h2 k).mp hk2
    rw [hk0] at hk2'
    simp at hk2'
  · by_cases h2 : m₂ = 0
    · subst h2
      have hk0 : k = 0 := (mem_dyadicJ_zero k).mp hk2
      have hk1' := (mem_dyadicJ_pos (by omega) k).mp hk1
      rw [hk0] at hk1'
      simp at hk1'
    · have hk1' := (mem_dyadicJ_pos (by omega) k).mp hk1
      have hk2' := (mem_dyadicJ_pos (by omega) k).mp hk2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : 2 ^ m₁ ≤ 2 ^ (m₂ - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      · have : 2 ^ m₂ ≤ 2 ^ (m₁ - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega

lemma mem_dyadicC_zero (k : ℤ) : k ∈ dyadicC 0 ↔ k = 0 := by simp [dyadicC]

lemma mem_dyadicC_pos {m : ℕ} (hm : 1 ≤ m) (k : ℤ) :
    k ∈ dyadicC m ↔ k.natAbs < 2 ^ (m + 1) := by
  have hm0 : m ≠ 0 := by omega
  simp only [dyadicC, ite_eq_right hm0, Finset.mem_Icc]
  have h2pos : (1 : ℕ) ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
  have hc : ((2 ^ (m + 1) : ℕ) : ℤ) = (2 : ℤ) ^ (m + 1) := by push_cast; rfl
  omega

lemma dyadicJ_subset_dyadicC (m : ℕ) : dyadicJ m ⊆ dyadicC m := by
  intro k hk
  by_cases hm : m = 0
  · subst hm; exact (mem_dyadicC_zero k).mpr ((mem_dyadicJ_zero k).mp hk)
  · have hm1 : 1 ≤ m := by omega
    have hk' := (mem_dyadicJ_pos hm1 k).mp hk
    refine (mem_dyadicC_pos hm1 k).mpr ?_
    have : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega


end AnisotropicAndGrowingD
end SolveAll.AdaptiveMinimaxNonparametricTesting

end

end Papers.adaptive_minimax_testing
