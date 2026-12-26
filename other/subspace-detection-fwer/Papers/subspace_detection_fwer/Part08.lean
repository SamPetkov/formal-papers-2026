module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Finite-Sample Error-Rate Control, Exact Support Recovery, and Sharpness
Obstructions under the Linear Subspace Model",
Hexagon 2612.01056v1 (30 November 2026), https://hexagonmath.org/2612.01056v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/subspace-detection-fwer-lean/tree/bdd162c927c4953f0bd04006cdcbb2a1427ad6a1
-/

public import Papers.subspace_detection_fwer.Part07

/-!
# Finite-Sample Error-Rate Control, Exact Support Recovery, and Sharpness Obstructions under the
Linear Subspace Model (Part 8)

Part 8 of 14 of the Lean 4 formalization of Hexagon `2612.01056v1`.
-/

namespace Papers.subspace_detection_fwer

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology Matrix
open Filter Set Function
namespace SolveAll.LinearSubspaceFiniteSampleFWERPower

attribute [local irreducible] unif01 shiftMeasure cantorProb expReal logReal
attribute [local irreducible] leb1 leb1Int leb2Int

lemma leb2Int_squeeze {c : ℝ} (hc : c ≠ 0) {F : ℝ × ℝ → ℝ≥0∞} (hF : IsUnitMeasurable F) :
    leb2Int (fun p => F (c * p.1, c⁻¹ * p.2)) = leb2Int F := by
  have hc' : c⁻¹ ≠ 0 := inv_ne_zero hc
  have hinner : ∀ x : ℝ, leb1Int (fun y => F (c * x, c⁻¹ * y)) =
      ENNReal.ofReal |c| * leb1Int (fun y => F (c * x, y)) := by
    intro x
    have hm_slice : Measurable (fun y : ℝ => (c * x, y)) :=
      (measurable_const (a := c * x)).prodMk measurable_id
    have h := leb1Int_mul_left hc' ((IsNNMeas.of_unit hF).comp hm_slice)
    simpa only [abs_inv, inv_inv] using h
  rw [leb2Int_def, leb2Int_def]
  rw [leb1Int_congr hinner]
  have hslice_m : IsNNMeas (fun x => leb1Int (fun y => F (c * x, y))) :=
    (leb1Int_slice_isNNMeas hF).comp (measurable_const_mul_real c measurable_id)
  rw [leb1Int_const_mul (ENNReal.ofReal |c|) ENNReal.ofReal_ne_top hslice_m,
    leb1Int_mul_left hc (leb1Int_slice_isNNMeas hF), ← mul_assoc,
    ← ENNReal.ofReal_mul (abs_nonneg c), mul_inv_cancel₀ (abs_ne_zero.mpr hc),
    ENNReal.ofReal_one, one_mul]

lemma leb2Int_neg_fst {F : ℝ × ℝ → ℝ≥0∞} (hF : IsUnitMeasurable F) :
    leb2Int (fun p => F (-p.1, p.2)) = leb2Int F := by
  rw [leb2Int_def, leb2Int_def]
  exact leb1Int_neg (leb1Int_slice_isNNMeas hF)

/-- Exact 2D rotation invariance of 2D Lebesgue measure via Paeth's 3-shear factorization. -/
lemma leb2Int_rot {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) {F : ℝ × ℝ → ℝ≥0∞} (hF : IsUnitMeasurable F) :
    leb2Int (fun p => F (c * p.1 - s * p.2, s * p.1 + c * p.2)) = leb2Int F := by
  by_cases hc : c = 0
  · subst hc
    have hs2 : s ^ 2 = 1 := by linarith
    rcases sq_eq_one_iff.mp hs2 with rfl | rfl
    · have heq : (fun p : ℝ × ℝ => F (0 * p.1 - 1 * p.2, 1 * p.1 + 0 * p.2)) =
          fun p => F (-p.2, p.1) := by ext ⟨x, y⟩; ring_nf
      rw [heq]
      have hF1 : IsUnitMeasurable (fun p : ℝ × ℝ => F (-p.1, p.2)) :=
        hF.comp ((measurable_neg_real measurable_fst).prodMk measurable_snd)
      rw [← leb2Int_swap hF1]
      exact leb2Int_neg_fst hF
    · have heq : (fun p : ℝ × ℝ => F (0 * p.1 - (-1) * p.2, (-1) * p.1 + 0 * p.2)) =
          fun p => F (p.2, -p.1) := by ext ⟨x, y⟩; ring_nf
      rw [heq]
      have hF1 : IsUnitMeasurable (fun p : ℝ × ℝ => F (p.2, p.1)) := hF.comp measurable_swap
      have hF2 : (fun p : ℝ × ℝ => F (p.2, -p.1)) = fun p =>
        (fun q : ℝ × ℝ => F (q.2, q.1)) (-p.1, p.2) := rfl
      rw [hF2, leb2Int_neg_fst hF1, ← leb2Int_swap hF]
  · set G₁ : ℝ × ℝ → ℝ≥0∞ := fun p => F (p.1, p.2 + (s / c) * p.1)
    set G₂ : ℝ × ℝ → ℝ≥0∞ := fun p => G₁ (c * p.1, c⁻¹ * p.2)
    have hG1 : IsUnitMeasurable G₁ :=
      hF.comp
        (measurable_fst.prodMk (measurable_add_real measurable_snd (measurable_const_mul_real (s /
        c) measurable_fst)))
    have hG2 : IsUnitMeasurable G₂ :=
      hG1.comp
        ((measurable_const_mul_real c measurable_fst).prodMk
        (measurable_const_mul_real c⁻¹ measurable_snd))
    have hcomp : (fun p : ℝ × ℝ => F (c * p.1 - s * p.2, s * p.1 + c * p.2)) =
        fun p => G₂ (p.1 + (-(s / c)) * p.2, p.2) := by
      ext ⟨x, y⟩
      simp only [G₂, G₁]
      congr 1; ext
      · field_simp [hc]; ring
      · have h1 : c⁻¹ * y + s / c * (c * (x + -(s / c) * y)) = s * x + ((1 - s ^ 2) / c) * y := by
          field_simp [hc]; ring
        have h2 : 1 - s ^ 2 = c ^ 2 := by linarith
        rw [h1, h2]
        field_simp [hc]
    rw [hcomp, leb2Int_shear_horiz (-(s / c)) hG2, leb2Int_squeeze hc hG1,
      leb2Int_shear_vert (s / c) hF]

/-! ### Exact Standard Normal Probability Measure `stdNormalProb` and `noiseProb` -/

/-- Unnormalized Gaussian kernel `exp(-x² / 2)`. -/
noncomputable def gaussKernel (x : ℝ) : ℝ := expReal (-(x ^ 2) / 2)

lemma gaussKernel_pos (x : ℝ) : 0 < gaussKernel x := expReal_pos _

lemma gaussKernel_le_one (x : ℝ) : gaussKernel x ≤ 1 := by
  unfold gaussKernel
  rw [← expReal_zero]
  exact expReal_mono (by nlinarith [sq_nonneg x])

lemma gaussKernel_continuous : Continuous gaussKernel :=
  expReal_continuous.comp ((continuous_pow 2).neg.div_const 2)

lemma gaussKernel_measurable : Measurable gaussKernel :=
  measurable_of_continuous_borel gaussKernel_continuous

lemma gaussKernel_neg (x : ℝ) : gaussKernel (-x) = gaussKernel x := by
  simp [gaussKernel]

/-- Exact Gaussian normalizing constant `Z = ∫_ℝ exp(-x² / 2) dx`. -/
noncomputable def gaussZ : ℝ≥0∞ :=
  leb1Int (fun x => ENNReal.ofReal (gaussKernel x))

lemma gaussZ_pos : 0 < gaussZ := by
  unfold gaussZ; rw [leb1Int_def]
  calc (0 : ℝ≥0∞)
      < ENNReal.ofReal (expReal (-1 / 2)) := ENNReal.ofReal_pos.mpr (expReal_pos _)
    _ = nnIntegral unif01 (fun _ => ENNReal.ofReal (expReal (-1 / 2))) :=
        (nnIntegral_const_ofReal unif01 (expReal_pos _).le).symm
    _ ≤ nnIntegral unif01 (fun u => ENNReal.ofReal (gaussKernel (u + ((0 : ℤ) : ℝ)))) := by
        have hm1 :=
          ofReal_measurable_level_sets (h := fun _ : ℝ => expReal (-1 / 2)) measurable_const
        have hm2 := ofReal_measurable_level_sets (h := fun u : ℝ => gaussKernel (u + ((0 : ℤ) : ℝ)))
          (gaussKernel_measurable.comp
            (measurable_of_continuous_borel (continuous_id.add (continuous_const (y :=
            ((0 : ℤ) : ℝ))))))
        let f1 : ℝ → ℝ≥0∞ :=
          fun u => if u ∈ Set.Icc (0 : ℝ) 1 then ENNReal.ofReal (expReal (-1 / 2)) else 0
        have hf1_eq : nnIntegral unif01 (fun _ => ENNReal.ofReal (expReal (-1 / 2))) =
          nnIntegral unif01 f1 := by
          refine nnIntegral_congr_ae unif01 hm1.1 hm1.2
            (IsNNMeas.indicator (measurableSet_Icc_real 0 1) hm1).1
            (IsNNMeas.indicator (measurableSet_Icc_real 0 1) hm1).2
            (measurableSet_Icc_real 0 1) unif01_Icc01_compl fun u hu =>
              by dsimp only [f1]; rw [ite_eq_left hu]
        rw [hf1_eq]
        refine nnIntegral_mono unif01
          (IsNNMeas.indicator (measurableSet_Icc_real 0 1) hm1).1
          (IsNNMeas.indicator (measurableSet_Icc_real 0 1) hm1).2 hm2.1 hm2.2 fun u => ?_
        dsimp only [f1]; split_ifs with hu
        · apply ENNReal.ofReal_le_ofReal
          simp only [Int.cast_zero, add_zero, gaussKernel]
          apply expReal_mono
          have hu2 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
          linarith
        · exact zero_le
    _ ≤ ∑' k : ℤ, nnIntegral unif01 (fun u => ENNReal.ofReal (gaussKernel (u + (k : ℝ)))) :=
        le_tsum (fun k : ℤ =>
          nnIntegral unif01 (fun u => ENNReal.ofReal (gaussKernel (u + (k : ℝ))))) (0 : ℤ)

lemma gaussZ_ne_zero : gaussZ ≠ 0 := ne_of_gt gaussZ_pos

lemma ennreal_tsum_eq_zero_add (g : ℕ → ℝ≥0∞) :
    (∑' n : ℕ, g n) = g 0 + ∑' n : ℕ, g (n + 1) := by
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]
  apply le_antisymm
  · refine iSup_le fun N => ?_
    rcases N with _ | N
    · simp
    · rw [Finset.sum_range_succ', add_comm]
      exact le_iSup (fun M => g 0 + ∑ n ∈ Finset.range M, g (n + 1)) N
  · refine iSup_le fun N => ?_
    rw [add_comm, ← Finset.sum_range_succ']
    exact le_iSup (fun M => ∑ n ∈ Finset.range M, g n) (N + 1)

lemma gaussZ_ne_top : gaussZ ≠ ⊤ := by
  have hdom : ∀ x : ℝ, gaussKernel x ≤ expReal (1 / 2) * expReal (-|x|) := by
    intro x
    rw [← expReal_add]
    apply expReal_mono
    have hsq : (|x| - 1) ^ 2 ≥ 0 := sq_nonneg _
    have hxx : |x| ^ 2 = x ^ 2 := sq_abs x
    linarith
  have hterm : ∀ k : ℤ, nnIntegral unif01 (fun u => ENNReal.ofReal (gaussKernel (u + (k : ℝ)))) ≤
      ENNReal.ofReal (expReal (1 / 2) * expReal (-(k.natAbs : ℝ) + 1)) := by
    intro k
    have hm1 := ofReal_measurable_level_sets (h := fun u : ℝ => gaussKernel (u + (k : ℝ)))
      (gaussKernel_measurable.comp
        (measurable_of_continuous_borel (continuous_id.add (continuous_const (y := (k : ℝ))))))
    have hm2 := ofReal_measurable_level_sets
      (h := fun _ : ℝ => expReal (1 / 2) * expReal (-(k.natAbs : ℝ) + 1)) measurable_const
    let g1 : ℝ → ℝ≥0∞ :=
      fun u => if u ∈ Set.Icc (0 : ℝ) 1 then ENNReal.ofReal (gaussKernel (u + (k : ℝ))) else 0
    have hg1_eq : nnIntegral unif01 (fun u => ENNReal.ofReal (gaussKernel (u + (k : ℝ)))) =
      nnIntegral unif01 g1 := by
      refine nnIntegral_congr_ae unif01 hm1.1 hm1.2
        (IsNNMeas.indicator (measurableSet_Icc_real 0 1) hm1).1
        (IsNNMeas.indicator (measurableSet_Icc_real 0 1) hm1).2
        (measurableSet_Icc_real 0 1) unif01_Icc01_compl fun u hu =>
          by dsimp only [g1]; rw [ite_eq_left hu]
    rw [hg1_eq, ← nnIntegral_const_ofReal unif01 (mul_nonneg (expReal_pos _).le (expReal_pos _).le)]
    refine nnIntegral_mono unif01
      (IsNNMeas.indicator (measurableSet_Icc_real 0 1) hm1).1
      (IsNNMeas.indicator (measurableSet_Icc_real 0 1) hm1).2 hm2.1 hm2.2 fun u => ?_
    dsimp only [g1]; split_ifs with hu
    · apply ENNReal.ofReal_le_ofReal
      refine (hdom (u + (k : ℝ))).trans ?_
      apply mul_le_mul_of_nonneg_left _ (expReal_pos _).le
      apply expReal_mono
      have habs : (k.natAbs : ℝ) - 1 ≤ |u + (k : ℝ)| := by
        have hkabs : |(k : ℝ)| = (k.natAbs : ℝ) := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
        have htri := abs_sub_abs_le_abs_sub (k : ℝ) (-u)
        simp only [sub_neg_eq_add, abs_neg] at htri
        rw [add_comm, hkabs, abs_of_nonneg hu.1] at htri
        linarith [hu.2]
      linarith
    · exact zero_le
  have hsum_le : gaussZ ≤ ∑' k : ℤ,
    ENNReal.ofReal (expReal (1 / 2) * expReal (-(k.natAbs : ℝ) + 1)) := by
    unfold gaussZ; rw [leb1Int_def]; exact tsum_le_tsum hterm
  have hgeom_r : expReal (-1) < 1 :=
    calc expReal (-1) < expReal 0 := expReal_strictMono (by norm_num)
      _ = 1 := expReal_zero
  have hnat_sum : (∑' n : ℕ, ENNReal.ofReal (expReal (1 / 2) * expReal (-(n : ℝ) + 1))) < ⊤ := by
    have hpow : ∀ n : ℕ, expReal (1 / 2) * expReal (-(n : ℝ) + 1) =
        expReal (3 / 2) * (expReal (-1)) ^ n := by
      intro n
      have hnp : expReal (-(n : ℝ)) = (expReal (-1)) ^ n := by
        induction n with
        | zero => simp [expReal_zero]
        | succ n ih =>
          rw [pow_succ, ← ih, ← expReal_add]
          congr 1; push_cast; ring
      rw [← hnp, ← expReal_add, ← expReal_add]
      congr 1; ring
    simp_rw [hpow, ENNReal.ofReal_mul (expReal_pos _).le, ENNReal.ofReal_pow (expReal_pos _).le]
    rw [ENNReal.tsum_mul_left]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr (by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hgeom_r))
  have hint_le : (∑' k : ℤ, ENNReal.ofReal (expReal (1 / 2) * expReal (-(k.natAbs : ℝ) + 1))) ≤
      2 * (∑' n : ℕ, ENNReal.ofReal (expReal (1 / 2) * expReal (-(n : ℝ) + 1))) := by
    let f : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (expReal (1 / 2) * expReal (-(n : ℝ) + 1))
    have hsplit : (∑' k : ℤ, f k.natAbs) = f 0 + (∑' n : ℕ, f (n + 1)) + (∑' n : ℕ, f (n + 1)) := by
      let e : (Unit ⊕ ℕ) ⊕ ℕ ≃ ℤ :=
        { toFun := fun x => match x with
            | Sum.inl (Sum.inl ()) => 0
            | Sum.inl (Sum.inr n) => ((n + 1 : ℕ) : ℤ)
            | Sum.inr n => -((n + 1 : ℕ) : ℤ)
          invFun := fun k =>
            if k = 0 then Sum.inl (Sum.inl ())
            else if 0 < k then Sum.inl (Sum.inr (k.natAbs - 1))
            else Sum.inr (k.natAbs - 1)
          left_inv := by
            rintro ((⟨⟩ | n) | n)
            · simp
            · dsimp only
              have h1 : ((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
              have h2 : (0 : ℤ) < ((n + 1 : ℕ) : ℤ) := by omega
              rw [ite_eq_right h1, ite_eq_left h2]
              simp only [Int.natAbs_natCast, Nat.add_sub_cancel]
            · dsimp only
              have h1 : -((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
              have h2 : ¬((0 : ℤ) < -((n + 1 : ℕ) : ℤ)) := by omega
              rw [ite_eq_right h1, ite_eq_right h2]
              simp only [Int.natAbs_neg, Int.natAbs_natCast, Nat.add_sub_cancel]
          right_inv := by
            intro k
            by_cases h0 : k = 0
            · simp [h0]
            · by_cases hp : 0 < k
              · simp only [ite_eq_right h0, ite_eq_left hp]; omega
              · simp only [ite_eq_right h0, ite_eq_right hp]; omega }
      rw [← e.tsum_eq (fun k => f k.natAbs),
        Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable,
        Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable, tsum_fintype]
      simp only [Fintype.univ_punit, Finset.sum_singleton, e, Equiv.coe_fn_mk, Int.natAbs_zero,
        Int.natAbs_neg, Int.natAbs_natCast]
    rw [hsplit]
    have h0tail : f 0 + ∑' n : ℕ, f (n + 1) = ∑' n : ℕ, f n :=
      (ennreal_tsum_eq_zero_add f).symm
    have htail : (∑' n : ℕ, f (n + 1)) ≤ ∑' n : ℕ, f n := by
      rw [← h0tail]; exact le_add_self
    rw [h0tail, two_mul]
    exact add_le_add_right htail _
  exact ne_top_of_le_ne_top (ne_of_lt (ENNReal.mul_lt_top (by norm_num) hnat_sum))
    (hsum_le.trans hint_le)

lemma gaussKernel_unitMeasurable : IsUnitMeasurable (fun x : ℝ => ENNReal.ofReal (gaussKernel x)) :=
  ⟨fun x => by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (gaussKernel_le_one x),
   (IsNNMeas.of_ofReal gaussKernel_measurable).1,
   (IsNNMeas.of_ofReal gaussKernel_measurable).2⟩

open Classical in
/-- Exact standard normal probability measure `N(0, 1)` on `(ℝ, borelMS ℝ)`. -/
noncomputable def stdNormalProb : ProbMeas ℝ where
  toFun E := gaussZ⁻¹ * leb1Int (fun x => if x ∈ E then ENNReal.ofReal (gaussKernel x) else 0)
  empty := by
    simpa using congrArg (gaussZ⁻¹ * ·) leb1Int_zero
  univ := by
    simp only [Set.mem_univ, ↓reduceIte]
    exact ENNReal.inv_mul_cancel gaussZ_ne_zero gaussZ_ne_top
  m_iUnion f hf hd := by
    rw [ENNReal.tsum_mul_left]
    congr 1
    have hpt : ∀ x : ℝ, (if x ∈ ⋃ n, f n then ENNReal.ofReal (gaussKernel x) else 0) =
        ∑' n : ℕ, (if x ∈ f n then ENNReal.ofReal (gaussKernel x) else 0) := by
      intro x
      by_cases hx : x ∈ ⋃ n, f n
      · rw [ite_eq_left hx]
        obtain ⟨n₀, hn₀⟩ := Set.mem_iUnion.mp hx
        rw [tsum_eq_single n₀]
        · rw [ite_eq_left hn₀]
        · intro n hne
          have hnot : x ∉ f n := fun hxn => Set.disjoint_left.mp (hd hne) hxn hn₀
          rw [ite_eq_right hnot]
      · rw [ite_eq_right hx]
        symm
        apply tsum_eq_zero_iff.mpr
        intro n
        have hnot : x ∉ f n := fun hxn => hx (Set.mem_iUnion.mpr ⟨n, hxn⟩)
        rw [ite_eq_right hnot]
    rw [leb1Int_congr hpt]
    simp_rw [leb1Int_def]
    have hinner : ∀ k : ℤ,
        nnIntegral unif01 (fun u =>
          ∑' n : ℕ, if u + (k : ℝ) ∈ f n then ENNReal.ofReal (gaussKernel (u + (k : ℝ))) else 0) =
        ∑' n : ℕ,
          nnIntegral unif01 (fun u =>
          if u + (k : ℝ) ∈ f n then ENNReal.ofReal (gaussKernel (u + (k : ℝ))) else 0) := by
      intro k
      have hm : Measurable (fun u : ℝ => u + (k : ℝ)) :=
        measurable_of_continuous_borel (continuous_id.add (continuous_const (y := (k : ℝ))))
      have hunit : ∀ n,
        IsUnitMeasurable (fun u : ℝ =>
        if u + (k : ℝ) ∈ f n then ENNReal.ofReal (gaussKernel (u + (k : ℝ))) else 0) :=
        fun n => (gaussKernel_unitMeasurable.mul_indicator (hf n)).comp hm
      rw [(nnIntegral_tsum_unit_nat unif01 hunit).2]
      exact tsum_congr fun n => (nnIntegral_eq_probExpect unif01 (hunit n)).symm
    simp_rw [hinner]
    exact tsum_comm

/-- Exact density integration formula for `stdNormalProb`. -/
lemma nnIntegral_stdNormalProb {f : ℝ → ℝ≥0∞} (hf : IsNNMeas f) :
    nnIntegral stdNormalProb f =
      gaussZ⁻¹ * leb1Int (fun x => f x * ENNReal.ofReal (gaussKernel x)) := by
  have hstep : ∀ K n : ℕ,
      ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * ∑ j ∈ Finset.range (2 ^ n),
        stdNormalProb {x | ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤
          min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞))} =
      gaussZ⁻¹ * leb1Int (fun x =>
        (((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * ∑ j ∈ Finset.range (2 ^ n),
          (if ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤
            min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) then 1 else 0)) *
        ENNReal.ofReal (gaussKernel x)) := by
    intro K n
    have hunitK := isUnitMeasurable_min_one_div_two_pow K hf.1 hf.2
    have hlhs : ∀ j ∈ Finset.range (2 ^ n),
        stdNormalProb {x | ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤
          min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞))} =
        gaussZ⁻¹ * leb1Int (fun x =>
          (if ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤
            min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) then 1 else 0) *
          ENNReal.ofReal (gaussKernel x)) := by
      intro j _
      unfold stdNormalProb; dsimp only
      congr 1; refine leb1Int_congr fun x => ?_
      by_cases hx : ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞))
      · simp only [Set.mem_ofPred_eq, ite_eq_left hx, one_mul]
      · simp only [Set.mem_ofPred_eq, ite_eq_right hx, zero_mul]
    rw [Finset.sum_congr rfl hlhs, ← Finset.mul_sum, mul_left_comm]
    congr 1
    have hsum_leb : ∑ j ∈ Finset.range (2 ^ n),
        leb1Int (fun x =>
          (if ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤
          min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) then 1 else 0) *
          ENNReal.ofReal (gaussKernel x)) =
        leb1Int (fun x => (∑ j ∈ Finset.range (2 ^ n),
          if ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤
            min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) then (1 : ℝ≥0∞) else 0) *
          ENNReal.ofReal (gaussKernel x)) := by
      simp_rw [leb1Int_def]
      rw [← Summable.tsum_finsetSum (s := Finset.range (2 ^ n)) fun _ _ => CompleteLattice.summable]
      refine tsum_congr fun k => ?_
      have hm : Measurable (fun u : ℝ => u + (k : ℝ)) :=
        measurable_of_continuous_borel (continuous_id.add (continuous_const (y := (k : ℝ))))
      have hu : ∀ j ∈ Finset.range (2 ^ n), IsUnitMeasurable (fun u : ℝ =>
          (if ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤
            min 1 (f (u + (k : ℝ)) / ((2 ^ K : ℕ) : ℝ≥0∞)) then (1 : ℝ≥0∞) else 0) *
          ENNReal.ofReal (gaussKernel (u + (k : ℝ)))) := by
        intro j _
        have heq : (fun u : ℝ =>
            (if ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤
              min 1 (f (u + (k : ℝ)) / ((2 ^ K : ℕ) : ℝ≥0∞)) then (1 : ℝ≥0∞) else 0) *
            ENNReal.ofReal (gaussKernel (u + (k : ℝ)))) =
            fun u : ℝ =>
              if u + (k : ℝ) ∈ {x | ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤
              min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞))}
              then ENNReal.ofReal (gaussKernel (u + (k : ℝ))) else 0 := by
          ext u; simp only [Set.mem_ofPred_eq]; split_ifs <;> simp
        rw [heq]
        exact (gaussKernel_unitMeasurable.mul_indicator (hunitK.2.1 _)).comp hm
      have hfin := (nnIntegral_finset_sum_unit unif01 (Finset.range (2 ^ n)) _ hu).2
      have hdist : (fun u : ℝ => ∑ j ∈ Finset.range (2 ^ n),
          (if ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤
            min 1 (f (u + (k : ℝ)) / ((2 ^ K : ℕ) : ℝ≥0∞)) then (1 : ℝ≥0∞) else 0) *
          ENNReal.ofReal (gaussKernel (u + (k : ℝ)))) =
          fun u : ℝ => (∑ j ∈ Finset.range (2 ^ n),
          if ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤
            min 1 (f (u + (k : ℝ)) / ((2 ^ K : ℕ) : ℝ≥0∞)) then (1 : ℝ≥0∞) else 0) *
          ENNReal.ofReal (gaussKernel (u + (k : ℝ))) := by
        ext u; rw [Finset.sum_mul]
      rw [← hdist, hfin]
      exact Finset.sum_congr rfl fun j hj => nnIntegral_eq_probExpect unif01 (hu j hj)
    have hsum_meas : IsNNMeas (fun x : ℝ => (∑ j ∈ Finset.range (2 ^ n),
        if ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤
          min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) then (1 : ℝ≥0∞) else 0) *
        ENNReal.ofReal (gaussKernel x)) := by
      have hunit_j : ∀ j ∈ Finset.range (2 ^ n), IsUnitMeasurable (fun x : ℝ =>
          (if ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤
            min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) then (1 : ℝ≥0∞) else 0) *
          ENNReal.ofReal (gaussKernel x)) := fun j _ => by
        have heq : (fun x : ℝ =>
            (if ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤
              min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) then (1 : ℝ≥0∞) else 0) *
            ENNReal.ofReal (gaussKernel x)) =
            fun x => if x ∈ {x | ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤
              min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞))}
              then ENNReal.ofReal (gaussKernel x) else 0 := by
          ext x; simp only [Set.mem_ofPred_eq]; split_ifs <;> simp
        rw [heq]; exact gaussKernel_unitMeasurable.mul_indicator (hunitK.2.1 _)
      have hrew : (fun x : ℝ => (∑ j ∈ Finset.range (2 ^ n),
          if ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤
            min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) then (1 : ℝ≥0∞) else 0) *
          ENNReal.ofReal (gaussKernel x)) =
          fun x => ∑ j ∈ Finset.range (2 ^ n),
          (if ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤
            min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) then (1 : ℝ≥0∞) else 0) *
          ENNReal.ofReal (gaussKernel x) := by ext x; rw [Finset.sum_mul]
      rw [hrew]
      exact (nnIntegral_finset_sum_unit unif01 (Finset.range (2 ^ n)) _ hunit_j).1
    rw [hsum_leb,
      ← leb1Int_const_mul ((2 ^ n : ℕ) :
      ℝ≥0∞)⁻¹ (ENNReal.inv_ne_top.mpr (ennreal_two_pow_ne_zero n)) hsum_meas]
    exact leb1Int_congr fun x => by ring
  have hdyadic_pt : ∀ (a : ℝ≥0∞), a ≤ 1 →
      Monotone (fun n : ℕ => ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
        ∑ j ∈ Finset.range (2 ^ n),
          if ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ a then (1 : ℝ≥0∞) else 0) ∧
      (⨆ n : ℕ, ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
        ∑ j ∈ Finset.range (2 ^ n),
          if ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ a then (1 : ℝ≥0∞) else 0) = a := by
    intro a ha
    have hdirac : ∀ n : ℕ,
        dyadicL n (ProbMeas.dirac ()) (fun _ : Unit => a) =
        ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
          ∑ j ∈ Finset.range (2 ^ n),
            if ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤ a then (1 : ℝ≥0∞) else 0 := by
      intro n; unfold dyadicL ProbMeas.dirac; simp
    have hunit : IsUnitMeasurable (fun _ : Unit => a) := IsUnitMeasurable.of_const a ha
    refine ⟨monotone_nat_of_le_succ fun n =>
      by rw [← hdirac n, ← hdirac (n + 1)]; exact dyadicL_mono_step n _ hunit, ?_⟩
    simp_rw [← hdirac]
    exact probExpect_const (ProbMeas.dirac ()) a ha
  have hsup_step_meas : ∀ K n : ℕ, IsNNMeas (fun x : ℝ =>
      (((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
        ∑ j ∈ Finset.range (2 ^ n),
          if ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤
            min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) then (1 : ℝ≥0∞) else 0) *
        ENNReal.ofReal (gaussKernel x)) := by
    intro K n
    have hunitK := isUnitMeasurable_min_one_div_two_pow K hf.1 hf.2
    have hunit_j : ∀ j ∈ Finset.range (2 ^ n), IsUnitMeasurable (fun x : ℝ =>
        if x ∈ {x | ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤
          min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞))}
        then ENNReal.ofReal (gaussKernel x) else 0) :=
      fun j _ => gaussKernel_unitMeasurable.mul_indicator (hunitK.2.1 _)
    have hrew : (fun x : ℝ => (((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
        ∑ j ∈ Finset.range (2 ^ n),
          if ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤
            min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) then (1 : ℝ≥0∞) else 0) *
        ENNReal.ofReal (gaussKernel x)) =
        fun x => ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ * ∑ j ∈ Finset.range (2 ^ n),
          (if x ∈ {x | ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤
            min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞))}
           then ENNReal.ofReal (gaussKernel x) else 0) := by
      ext x; rw [mul_assoc, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun j _ =>
        by simp only [Set.mem_ofPred_eq]; split_ifs <;> simp
    rw [hrew]
    exact (nnIntegral_finset_sum_unit unif01 (Finset.range (2 ^ n)) _ hunit_j).1.const_mul _
      (ENNReal.inv_ne_zero.mpr (ennreal_two_pow_ne_top n))
      (ENNReal.inv_ne_top.mpr (ennreal_two_pow_ne_zero n))
  have hunit_mul_meas : ∀ K : ℕ,
    IsNNMeas (fun x => min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) * ENNReal.ofReal (gaussKernel x)) := by
    intro K
    have hpt : (fun x => min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) * ENNReal.ofReal (gaussKernel x)) =
        fun x => ⨆ n : ℕ, (((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
          ∑ j ∈ Finset.range (2 ^ n),
            if ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤
              min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) then (1 : ℝ≥0∞) else 0) *
          ENNReal.ofReal (gaussKernel x) := by
      ext x; rw [← ENNReal.iSup_mul, (hdyadic_pt _ (min_le_left _ _)).2]
    rw [hpt]; exact IsNNMeas.iSup (hsup_step_meas K)
  unfold nnIntegral
  have hK_eq : ∀ K : ℕ,
      ((2 ^ K : ℕ) : ℝ≥0∞) *
        probExpect stdNormalProb (fun x => min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞))) =
      gaussZ⁻¹ *
        leb1Int (fun x => min ((2 ^ K : ℕ) : ℝ≥0∞) (f x) * ENNReal.ofReal (gaussKernel x)) := by
    intro K
    unfold probExpect dyadicL
    simp_rw [hstep K]
    rw [← ENNReal.mul_iSup, mul_left_comm, ← leb1Int_iSup_of_monotone (hsup_step_meas K)
      (fun n x => mul_le_mul_left ((hdyadic_pt _ (min_le_left _ _)).1 (Nat.le_succ n)) _)]
    have hpt_sup : ∀ x : ℝ,
        (⨆ n : ℕ, (((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ *
          ∑ j ∈ Finset.range (2 ^ n),
            if ((j + 1 : ℕ) : ℝ≥0∞) / ((2 ^ n : ℕ) : ℝ≥0∞) ≤
              min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) then (1 : ℝ≥0∞) else 0) *
          ENNReal.ofReal (gaussKernel x)) =
        min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) * ENNReal.ofReal (gaussKernel x) := fun x => by
      rw [← ENNReal.iSup_mul, (hdyadic_pt _ (min_le_left _ _)).2]
    rw [leb1Int_congr hpt_sup,
      ← leb1Int_const_mul ((2 ^ K : ℕ) : ℝ≥0∞) (ennreal_two_pow_ne_top K) (hunit_mul_meas K)]
    congr 1
    refine leb1Int_congr fun x => ?_
    rw [← mul_assoc]
    congr 1
    have hnz := ennreal_two_pow_ne_zero K
    have hnt := ennreal_two_pow_ne_top K
    rcases le_total ((2 ^ K : ℕ) : ℝ≥0∞) (f x) with hge | hle
    · have h1 : 1 ≤ f x / ((2 ^ K : ℕ) : ℝ≥0∞) :=
        (ENNReal.le_div_iff_mul_le (Or.inl hnz) (Or.inl hnt)).mpr (by simpa using hge)
      rw [min_eq_left h1, min_eq_left hge, mul_one]
    · have h1 : f x / ((2 ^ K : ℕ) : ℝ≥0∞) ≤ 1 :=
        ENNReal.div_le_of_le_mul (by simpa using hle)
      rw [min_eq_right h1, min_eq_right hle, mul_comm, ENNReal.div_mul_cancel hnz hnt]
  simp_rw [hK_eq]
  rw [← ENNReal.mul_iSup]
  congr 1
  have hKmeas : ∀ K : ℕ,
    IsNNMeas (fun x => min ((2 ^ K : ℕ) : ℝ≥0∞) (f x) * ENNReal.ofReal (gaussKernel x)) := by
    intro K
    have hrew : (fun x => min ((2 ^ K : ℕ) : ℝ≥0∞) (f x) * ENNReal.ofReal (gaussKernel x)) =
        fun x => ((2 ^ K : ℕ) : ℝ≥0∞) *
          (min 1 (f x / ((2 ^ K : ℕ) : ℝ≥0∞)) * ENNReal.ofReal (gaussKernel x)) := by
      ext x; rw [← mul_assoc]; congr 1
      have hnz := ennreal_two_pow_ne_zero K
      have hnt := ennreal_two_pow_ne_top K
      rcases le_total ((2 ^ K : ℕ) : ℝ≥0∞) (f x) with hge | hle
      · rw [min_eq_left hge,
          min_eq_left ((ENNReal.le_div_iff_mul_le (Or.inl hnz) (Or.inl hnt)).mpr (by
          simpa using hge)), mul_one]
      · rw [min_eq_right hle, min_eq_right (ENNReal.div_le_of_le_mul (by simpa using hle)),
          mul_comm, ENNReal.div_mul_cancel hnz hnt]
    rw [hrew]
    exact (hunit_mul_meas K).const_mul _ (ennreal_two_pow_ne_zero K) (ennreal_two_pow_ne_top K)
  rw [← leb1Int_iSup_of_monotone hKmeas (fun K x => mul_le_mul_left
    (min_le_min_right (f x) (by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ K))) _)]
  refine leb1Int_congr fun x => ?_
  rw [← ENNReal.iSup_mul]
  congr 1
  apply le_antisymm (iSup_le fun _ => min_le_right _ _)
  refine le_of_forall_lt fun b hb => ?_
  have hbt : b ≠ ⊤ := ne_top_of_lt hb
  obtain ⟨M, hM⟩ := exists_nat_gt b.toReal
  have hbM : b < ((2 ^ M : ℕ) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal hbt, ← ENNReal.ofReal_natCast]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (hM.trans_le (by exact_mod_cast Nat.lt_two_pow_self.le))
  exact lt_of_lt_of_le (lt_min hbM hb) (le_iSup (fun K : ℕ => min ((2 ^ K : ℕ) : ℝ≥0∞) (f x)) M)

open Classical in
lemma stdNormalProb_neg {E : Set ℝ} (hE : MeasurableSet E) :
    stdNormalProb ((fun x : ℝ => -x) ⁻¹' E) = stdNormalProb E := by
  unfold stdNormalProb; dsimp only
  congr 1
  have hrew : ∀ x : ℝ, (if x ∈ (fun x : ℝ => -x) ⁻¹' E then ENNReal.ofReal (gaussKernel x) else 0) =
      (fun y => if y ∈ E then ENNReal.ofReal (gaussKernel y) else 0) (-x) := fun x => by
    by_cases hx : -x ∈ E <;> simp [hx, gaussKernel_neg]
  rw [leb1Int_congr hrew]
  exact leb1Int_neg (IsNNMeas.of_unit (gaussKernel_unitMeasurable.mul_indicator hE))

lemma stdNormalProb_singleton (a : ℝ) : stdNormalProb {a} = 0 := by
  change gaussZ⁻¹ *
    leb1Int (fun x => if x ∈ ({a} : Set ℝ) then ENNReal.ofReal (gaussKernel x) else 0) = 0
  have hle : leb1Int (fun x => if x ∈ ({a} : Set ℝ) then ENNReal.ofReal (gaussKernel x) else 0) ≤
      leb1Int (fun x => if x ∈ ({a} : Set ℝ) then (1 : ℝ≥0∞) else 0) :=
    leb1Int_mono
      (IsNNMeas.of_unit (gaussKernel_unitMeasurable.mul_indicator (measurableSet_singleton_real a)))
      (IsNNMeas.of_unit (IsUnitMeasurable.of_indicator (measurableSet_singleton_real a) 1 le_rfl))
      fun x => by
        split_ifs
        · exact gaussKernel_unitMeasurable.1 x
        · exact le_rfl
  have h1 := leb1Int_indicator_one (measurableSet_singleton_real a)
  rw [leb1_singleton] at h1
  have hle0 : leb1Int (fun x => if x ∈ ({a} : Set ℝ) then ENNReal.ofReal (gaussKernel x) else 0)
      ≤ 0 := hle.trans_eq (by convert h1)
  rw [le_antisymm hle0 zero_le, mul_zero]

lemma stdNormalProb_Ioo_pos {a b : ℝ} (hab : a < b) : 0 < stdNormalProb (Set.Ioo a b) := by
  let c : ℝ := min (gaussKernel a) (gaussKernel b)
  have hc_pos : 0 < c := lt_min (gaussKernel_pos a) (gaussKernel_pos b)
  have hge : ∀ x ∈ Set.Ioo a b, c ≤ gaussKernel x := by
    intro x ⟨hax, hxb⟩
    have hx2 : x ^ 2 ≤ max (a ^ 2) (b ^ 2) := by
      rcases le_total 0 x with hx0 | hx0
      · exact (sq_le_sq.mpr (by
          rw [abs_of_nonneg hx0, abs_of_pos (lt_of_le_of_lt hx0 hxb)];
          exact hxb.le)).trans (le_max_right _ _)
      · exact (sq_le_sq.mpr (by
          rw [abs_of_nonpos hx0, abs_of_neg (lt_of_lt_of_le hax hx0)];
          linarith)).trans (le_max_left _ _)
    rcases max_choice (a ^ 2) (b ^ 2) with hmax | hmax
    · rw [hmax] at hx2
      exact (min_le_left _ _).trans (expReal_mono (by linarith))
    · rw [hmax] at hx2
      exact (min_le_right _ _).trans (expReal_mono (by linarith))
  have hlb : ENNReal.ofReal c * leb1 (Set.Ioo a b) ≤
      leb1Int (fun x => if x ∈ Set.Ioo a b then ENNReal.ofReal (gaussKernel x) else 0) := by
    rw [← leb1Int_indicator_one (measurableSet_Ioo_real a b),
      ← leb1Int_const_mul (ENNReal.ofReal c) ENNReal.ofReal_ne_top
        (IsNNMeas.of_unit (IsUnitMeasurable.of_indicator (measurableSet_Ioo_real a b) 1 le_rfl))]
    refine leb1Int_mono
      ((IsNNMeas.of_unit
        (IsUnitMeasurable.of_indicator (measurableSet_Ioo_real a b) 1 le_rfl)).const_mul
        (ENNReal.ofReal c) (ne_of_gt (ENNReal.ofReal_pos.mpr hc_pos)) ENNReal.ofReal_ne_top)
      (IsNNMeas.of_unit (gaussKernel_unitMeasurable.mul_indicator (measurableSet_Ioo_real a b)))
        fun x => ?_
    split_ifs with hx
    · rw [mul_one]; exact ENNReal.ofReal_le_ofReal (hge x hx)
    · simp
  have hpos1 : 0 < ENNReal.ofReal c * leb1 (Set.Ioo a b) := by
    rw [leb1_Ioo]
    exact ENNReal.mul_pos (ne_of_gt (ENNReal.ofReal_pos.mpr hc_pos))
      (ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)))
  unfold stdNormalProb; dsimp only
  have hcongr :
    leb1Int (fun x =>
    @ite ℝ≥0∞ (x ∈ Set.Ioo a b) (Classical.propDecidable _) (ENNReal.ofReal (gaussKernel x)) 0) =
      leb1Int (fun x => if x ∈ Set.Ioo a b then ENNReal.ofReal (gaussKernel x) else 0) :=
    leb1Int_congr fun x => by by_cases hx : x ∈ Set.Ioo a b <;> simp [hx]
  rw [hcongr]
  exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr gaussZ_ne_top)
    (ne_of_gt (lt_of_lt_of_le hpos1 hlb))

open Classical in
/-- Exact 2D rotation invariance of `prodProb stdNormalProb stdNormalProb`. -/
lemma prodProb_stdNormalProb_rot {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) :
    prodProb stdNormalProb stdNormalProb ((fun p : ℝ × ℝ =>
      (c * p.1 - s * p.2, s * p.1 + c * p.2)) ⁻¹' E) =
      prodProb stdNormalProb stdNormalProb E := by
  have hgk2_unit :
    IsUnitMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal (gaussKernel p.1 * gaussKernel p.2)) := by
    have hm : Measurable (fun p : ℝ × ℝ => gaussKernel p.1 * gaussKernel p.2) :=
      measurable_mul_real (gaussKernel_measurable.comp measurable_fst)
        (gaussKernel_measurable.comp measurable_snd)
    have h1 : ∀ p : ℝ × ℝ, ENNReal.ofReal (gaussKernel p.1 * gaussKernel p.2) ≤ 1 := fun p => by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by
        nlinarith [gaussKernel_le_one p.1, gaussKernel_le_one p.2,
          gaussKernel_pos p.1, gaussKernel_pos p.2])
    exact ⟨h1, (ofReal_measurable_level_sets hm).1, (ofReal_measurable_level_sets hm).2⟩
  have h2d : ∀ A : Set (ℝ × ℝ), MeasurableSet A →
      prodProb stdNormalProb stdNormalProb A =
      (gaussZ * gaussZ)⁻¹ *
        leb2Int (fun p =>
        if p ∈ A then ENNReal.ofReal (gaussKernel p.1 * gaussKernel p.2) else 0) := by
    intro A hA
    change probExpect stdNormalProb (fun x => stdNormalProb {y | (x, y) ∈ A}) = _
    rw [← nnIntegral_eq_probExpect stdNormalProb (isUnitMeasurable_slice stdNormalProb hA),
      nnIntegral_stdNormalProb (IsNNMeas.of_unit (isUnitMeasurable_slice stdNormalProb hA))]
    have hinner : ∀ x : ℝ, stdNormalProb {y | (x, y) ∈ A} * ENNReal.ofReal (gaussKernel x) =
        gaussZ⁻¹ *
          leb1Int (fun y =>
          if (x, y) ∈ A then ENNReal.ofReal (gaussKernel x * gaussKernel y) else 0) := by
      intro x
      unfold stdNormalProb; dsimp only
      rw [mul_assoc, mul_comm (leb1Int _)]
      congr 1
      have hslice_m : MeasurableSet {y : ℝ | (x, y) ∈ A} := hA.preimage measurable_prodMk_left
      have hcongr1 :
        leb1Int (fun y =>
        @ite ℝ≥0∞ (y ∈ {y | (x,
        y) ∈ A}) (Classical.propDecidable _) (ENNReal.ofReal (gaussKernel y)) 0) =
          leb1Int (fun y => if y ∈ {y | (x, y) ∈ A} then ENNReal.ofReal (gaussKernel y) else 0) :=
        leb1Int_congr fun y => by by_cases hy : (x, y) ∈ A <;> simp [hy]
      rw [hcongr1, ← leb1Int_const_mul (ENNReal.ofReal (gaussKernel x)) ENNReal.ofReal_ne_top
        (IsNNMeas.of_unit (gaussKernel_unitMeasurable.mul_indicator hslice_m))]
      refine leb1Int_congr fun y => ?_
      by_cases hy : (x, y) ∈ A
      · simp [hy, ENNReal.ofReal_mul (gaussKernel_pos x).le]
      · simp [hy]
    rw [leb1Int_congr hinner]
    have hF_unit :
      IsUnitMeasurable (fun p : ℝ × ℝ =>
      if p ∈ A then ENNReal.ofReal (gaussKernel p.1 * gaussKernel p.2) else 0) :=
      hgk2_unit.mul_indicator hA
    rw [leb1Int_const_mul gaussZ⁻¹ (ENNReal.inv_ne_top.mpr gaussZ_ne_zero)
      (leb1Int_slice_isNNMeas hF_unit),
      ← mul_assoc, ENNReal.mul_inv (Or.inl gaussZ_ne_zero) (Or.inl gaussZ_ne_top), leb2Int_def]
  have hrot_meas : Measurable (fun p : ℝ × ℝ => (c * p.1 - s * p.2, s * p.1 + c * p.2)) :=
    (measurable_add_real (measurable_const_mul_real c measurable_fst)
      (measurable_neg_real (measurable_const_mul_real s measurable_snd))).prodMk
    (measurable_add_real (measurable_const_mul_real s measurable_fst)
      (measurable_const_mul_real c measurable_snd))
  rw [h2d _ (hrot_meas hE), h2d E hE]
  congr 1
  have hF_unit :
    IsUnitMeasurable (fun p : ℝ × ℝ =>
    if p ∈ E then ENNReal.ofReal (gaussKernel p.1 * gaussKernel p.2) else 0) :=
    hgk2_unit.mul_indicator hE
  have hker_rot : ∀ p : ℝ × ℝ,
      gaussKernel (c * p.1 - s * p.2) * gaussKernel (s * p.1 + c * p.2) =
      gaussKernel p.1 * gaussKernel p.2 := by
    intro ⟨x, y⟩
    simp only [gaussKernel, ← expReal_add]
    congr 1
    have hsq : (c * x - s * y) ^ 2 + (s * x + c * y) ^ 2 = (c ^ 2 + s ^ 2) * (x ^ 2 + y ^ 2) := by
      ring
    rw [hcs, one_mul] at hsq
    linarith
  have hrew :
    (fun p : ℝ × ℝ => if p ∈ (fun p : ℝ × ℝ => (c * p.1 - s * p.2, s * p.1 + c * p.2)) ⁻¹' E
      then ENNReal.ofReal (gaussKernel p.1 * gaussKernel p.2) else 0) =
      fun p : ℝ × ℝ =>
        (fun q : ℝ × ℝ => if q ∈ E then ENNReal.ofReal (gaussKernel q.1 * gaussKernel q.2) else 0)
        (c * p.1 - s * p.2, s * p.1 + c * p.2) := by
    ext p; simp only [Set.mem_preimage]; rw [hker_rot p]
  rw [hrew]
  exact leb2Int_rot hcs hF_unit

lemma gaussZ_def : gaussZ = leb1Int (fun x => ENNReal.ofReal (gaussKernel x)) := rfl

open Classical in
lemma stdNormalProb_apply (E : Set ℝ) :
    stdNormalProb E =
      gaussZ⁻¹ * leb1Int (fun x => if x ∈ E then ENNReal.ofReal (gaussKernel x) else 0) := rfl

attribute [local irreducible] stdNormalProb gaussZ

/-- Standard Gaussian product probability measure `N(0, I_n)` on `Fin n → ℝ`. -/
noncomputable def stdNormalPi (n : ℕ) : ProbMeas (Fin n → ℝ) :=
  finPiProb (fun _ : Fin n => stdNormalProb)

/-- Centered 1D normal probability measure `N(0, σ²)`. -/
noncomputable def normalProb (σ : ℝ) : ProbMeas ℝ :=
  stdNormalProb.map (fun z => σ * z) (measurable_const_mul_real σ measurable_id)

/-- Isotropic `n`-dimensional Gaussian noise measure `N(0, σ² I_n)` on `Fin n → ℝ`. -/
noncomputable def noiseProb (n : ℕ) (σ : ℝ) : ProbMeas (Fin n → ℝ) :=
  finPiProb (fun _ : Fin n => normalProb σ)

lemma measurable_mulVec {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    Measurable (fun x : Fin k → ℝ => A.mulVec x) := by
  refine measurable_pi_iff.mpr fun i => ?_
  change Measurable (fun x : Fin k → ℝ => ∑ j : Fin k, A i j * x j)
  exact measurable_finset_sum_real Finset.univ _ fun j _ =>
    measurable_const_mul_real (A i j) (measurable_pi_apply j)

lemma noiseProb_eq_map_scale (n : ℕ) (σ : ℝ) {E : Set (Fin n → ℝ)} (hE : MeasurableSet E) :
    noiseProb n σ E = (stdNormalPi n).map (fun z i => σ * z i)
      (measurable_pi_iff.mpr fun i => measurable_const_mul_real σ (measurable_pi_apply i)) E := by
  refine ProbMeas.ext_of_piSystem generateFrom_univ_pi isPiSystem_univ_pi ?_ E hE
  rintro _ ⟨S, rfl⟩
  rw [noiseProb, finPiProb_univ_pi _ (fun i => (S i).val) (fun i => (S i).property)]
  change ∏ i : Fin n, stdNormalProb ((fun z => σ * z) ⁻¹' (S i).val) =
    stdNormalPi n ((fun z i => σ * z i) ⁻¹' Set.univ.pi fun i => (S i).val)
  have hpre : (fun z : Fin n → ℝ => fun i => σ * z i) ⁻¹' (Set.univ.pi fun i => (S i).val) =
      Set.univ.pi fun i => (fun z => σ * z) ⁻¹' (S i).val := by
    ext z; simp
  rw [hpre, stdNormalPi,
    finPiProb_univ_pi _ (fun i => (fun z => σ * z) ⁻¹' (S i).val)
      (fun i => (measurable_const_mul_real σ measurable_id) (S i).property)]

/-- Coordinate flip invariance of `stdNormalPi n`. -/
lemma stdNormalPi_coordFlip {n : ℕ} (i : Fin n) {E : Set (Fin n → ℝ)} (hE : MeasurableSet E) :
    stdNormalPi n ((coordFlipMat n i).mulVec ⁻¹' E) = stdNormalPi n E := by
  change (stdNormalPi n).map (coordFlipMat n i).mulVec (measurable_mulVec _) E = stdNormalPi n E
  refine ProbMeas.ext_of_piSystem generateFrom_univ_pi isPiSystem_univ_pi ?_ E hE
  rintro _ ⟨S, rfl⟩
  change stdNormalPi n ((coordFlipMat n i).mulVec ⁻¹' (Set.univ.pi fun k => (S k).val)) =
    stdNormalPi n (Set.univ.pi fun k => (S k).val)
  have hpre : (coordFlipMat n i).mulVec ⁻¹' (Set.univ.pi fun k => (S k).val) =
      Set.univ.pi fun k => if k = i then (fun x : ℝ => -x) ⁻¹' (S k).val else (S k).val := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    refine forall_congr' fun k => ?_
    rw [coordFlipMat_mulVec]
    split_ifs <;> simp
  rw [hpre, stdNormalPi,
    finPiProb_univ_pi _ _ (fun k =>
      by
        split_ifs
        · exact measurable_neg_real measurable_id (S k).property
        · exact (S k).property),
    finPiProb_univ_pi _ _ (fun k => (S k).property)]
  refine Finset.prod_congr rfl fun k _ => ?_
  split_ifs
  · exact stdNormalProb_neg (S k).property
  · rfl

/-- Givens rotation invariance of `stdNormalPi n`. -/
lemma stdNormalPi_givens {n : ℕ} {i j : Fin n} (hij : i ≠ j) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    {E : Set (Fin n → ℝ)} (hE : MeasurableSet E) :
    stdNormalPi n ((givensMat n i j c s).mulVec ⁻¹' E) = stdNormalPi n E := by
  change (stdNormalPi n).map (givensMat n i j c s).mulVec (measurable_mulVec _) E = stdNormalPi n E
  refine ProbMeas.ext_of_piSystem generateFrom_univ_pi isPiSystem_univ_pi ?_ E hE
  rintro _ ⟨S, rfl⟩
  change stdNormalPi n ((givensMat n i j c s).mulVec ⁻¹' (Set.univ.pi fun k => (S k).val)) =
    stdNormalPi n (Set.univ.pi fun k => (S k).val)
  -- Define `A : Set (ℝ × ℝ) := (S i).1 ×ˢ (S j).1` and `R_rot := {(x, y) | (c*x - s*y, s*x + c*y)
  -- ∈ A}`
  let A : Set (ℝ × ℝ) := (S i).val ×ˢ (S j).val
  let B : Set (ℝ × ℝ) := (fun p : ℝ × ℝ => (c * p.1 - s * p.2, s * p.1 + c * p.2)) ⁻¹' A
  have hAm : MeasurableSet A := (S i).property.prod (S j).property
  have hrot_m : Measurable (fun p : ℝ × ℝ => (c * p.1 - s * p.2, s * p.1 + c * p.2)) :=
    (measurable_add_real (measurable_const_mul_real c measurable_fst)
      (measurable_neg_real (measurable_const_mul_real s measurable_snd))).prodMk
    (measurable_add_real (measurable_const_mul_real s measurable_fst)
      (measurable_const_mul_real c measurable_snd))
  have hBm : MeasurableSet B := hrot_m hAm
  -- Show `stdNormalPi n {x | (x i, x j) ∈ C ∧ ∀ k ∉ {i, j}, x k ∈ S k} = prodProb stdNormalProb
  -- stdNormalProb C * ∏_{k ∉ {i, j}} stdNormalProb (S k)`
  -- for ANY measurable `C : Set (ℝ × ℝ)` by `ext_of_piSystem` on `ℝ × ℝ`!
  have hfact : ∀ C : Set (ℝ × ℝ), MeasurableSet C →
      stdNormalPi n {x : Fin n → ℝ | (x i, x j) ∈ C ∧ ∀ k : Fin n, k ≠ i → k ≠ j →
        x k ∈ (S k).val} =
      prodProb stdNormalProb stdNormalProb C *
        ∏ k ∈ (Finset.univ.erase i).erase j, stdNormalProb (S k).val := by
    have hrest_m : MeasurableSet {x : Fin n → ℝ | ∀ k : Fin n, k ≠ i → k ≠ j → x k ∈ (S k).val} :=
      by
      have heq : {x : Fin n → ℝ | ∀ k : Fin n, k ≠ i → k ≠ j → x k ∈ (S k).val} =
          ⋂ k : Fin n, ⋂ (_ : k ≠ i), ⋂ (_ : k ≠ j), (fun x : Fin n → ℝ => x k) ⁻¹' (S k).val := by
        ext x; simp
      rw [heq]
      exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
        MeasurableSet.iInter fun _ =>
        (measurable_pi_apply k) (S k).property
    let P_rest : ℝ≥0∞ := ∏ k ∈ (Finset.univ.erase i).erase j, stdNormalProb (S k).val
    by_cases hPr0 : P_rest = 0
    · intro C hC
      change _ = prodProb stdNormalProb stdNormalProb C * P_rest
      rw [hPr0, mul_zero]
      apply le_antisymm _ (zero_le)
      have hsub : {x : Fin n → ℝ | (x i, x j) ∈ C ∧ ∀ k : Fin n, k ≠ i → k ≠ j → x k ∈ (S k).val} ⊆
          Set.univ.pi (fun k => if k = i ∨ k = j then Set.univ else (S k).val) := by
        intro x hx k _
        dsimp only
        split_ifs with hk
        · trivial
        · push Not at hk; exact hx.2 k hk.1 hk.2
      have hm1 :
        MeasurableSet {x : Fin n → ℝ | (x i, x j) ∈ C ∧ ∀ k : Fin n, k ≠ i → k ≠ j →
        x k ∈ (S k).val} :=
        ((measurable_pi_apply i).prodMk (measurable_pi_apply j) hC).inter hrest_m
      have hm2 :
        MeasurableSet (Set.univ.pi fun k : Fin n =>
          if k = i ∨ k = j then Set.univ else (S k).val) :=
        MeasurableSet.univ_pi fun k => by
          split_ifs
          · exact MeasurableSet.univ
          · exact (S k).property
      refine (stdNormalPi n |>.mono hm1 hm2 hsub).trans ?_
      rw [stdNormalPi,
        finPiProb_univ_pi _ _ (fun k =>
          by
            split_ifs
            · exact MeasurableSet.univ
            · exact (S k).property)]
      have hprod_eq : ∏ k : Fin n,
        stdNormalProb (if k = i ∨ k = j then Set.univ else (S k).val) = P_rest := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨hij.symm,
            Finset.mem_univ j⟩)]
        simp only [or_true, true_or, ↓reduceIte, stdNormalProb.univ, one_mul]
        refine Finset.prod_congr rfl fun k hk => ?_
        simp only [Finset.mem_erase] at hk
        rw [ite_eq_right (by tauto)]
      rw [hprod_eq, hPr0]
    · have hPr_nt : P_rest ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top (Finset.prod_le_one fun k _ =>
          stdNormalProb.le_one (S k).property)
      let Q : ProbMeas (ℝ × ℝ) :=
        { toFun := fun C => P_rest⁻¹ *
            stdNormalPi n {x : Fin n → ℝ | (x i, x j) ∈ C ∧ ∀ k : Fin n, k ≠ i → k ≠ j →
              x k ∈ (S k).val}
          empty := by simp [(stdNormalPi n).empty]
          univ := by
            have heq :
              {x : Fin n → ℝ | (x i, x j) ∈ (Set.univ : Set (ℝ × ℝ)) ∧ ∀ k : Fin n, k ≠ i → k ≠ j →
              x k ∈ (S k).val} =
                Set.univ.pi fun k : Fin n => if k = i ∨ k = j then Set.univ else (S k).val := by
              ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, Set.mem_univ_pi]
              constructor
              · intro h k; split_ifs with hk
                · trivial
                · push Not at hk; exact h k hk.1 hk.2
              · intro h k hki hkj; have := h k; rwa [ite_eq_right (by tauto)] at this
            rw [heq, stdNormalPi,
              finPiProb_univ_pi _ _ (fun k =>
                by
            split_ifs
            · exact MeasurableSet.univ
            · exact (S k).property)]
            have hprod_eq : ∏ k : Fin n,
              stdNormalProb (if k = i ∨ k = j then Set.univ else (S k).val) = P_rest := by
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
                ← Finset.mul_prod_erase (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨hij.symm,
                  Finset.mem_univ j⟩)]
              simp only [or_true, true_or, ↓reduceIte, stdNormalProb.univ, one_mul]
              refine Finset.prod_congr rfl fun k hk => ?_
              simp only [Finset.mem_erase] at hk
              rw [ite_eq_right (by tauto)]
            rw [hprod_eq, ENNReal.inv_mul_cancel hPr0 hPr_nt]
          m_iUnion := fun f hf hd => by
            have hu :
              {x : Fin n → ℝ | (x i, x j) ∈ ⋃ m, f m ∧ ∀ k, k ≠ i → k ≠ j → x k ∈ (S k).val} =
                ⋃ m, {x : Fin n → ℝ | (x i, x j) ∈ f m ∧ ∀ k, k ≠ i → k ≠ j → x k ∈ (S k).val} := by
              ext x; simp
            have hmf : ∀ m,
              MeasurableSet {x : Fin n → ℝ | (x i, x j) ∈ f m ∧ ∀ k : Fin n, k ≠ i → k ≠ j →
              x k ∈ (S k).val} :=
              fun m => ((measurable_pi_apply i).prodMk (measurable_pi_apply j) (hf m)).inter hrest_m
            rw [hu, (stdNormalPi n).m_iUnion _ hmf
              (fun a b hab => by
                change Disjoint _ _
                rw [Set.disjoint_left]; intro x hxa hxb
                exact Set.disjoint_left.mp (hd hab) hxa.1 hxb.1),
              ENNReal.tsum_mul_left] }
      intro C hC
      have hQeq : Q C = prodProb stdNormalProb stdNormalProb C := by
        refine ProbMeas.ext_of_piSystem generateFrom_prod.symm isPiSystem_prod_measurable ?_ C hC
        rintro _ ⟨s1, hs1, s2, hs2, rfl⟩
        rw [prodProb_prod stdNormalProb stdNormalProb hs1 hs2]
        change P_rest⁻¹ * stdNormalPi n _ = _
        have heq : {x : Fin n → ℝ | (x i, x j) ∈ s1 ×ˢ s2 ∧ ∀ k, k ≠ i → k ≠ j → x k ∈ (S k).val} =
            Set.univ.pi fun k : Fin n => if k = i then s1 else if k = j then s2 else (S k).val := by
          ext x; simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ_pi]
          constructor
          · rintro ⟨⟨h1, h2⟩, hrest⟩ k
            split_ifs with hki hkj
            · rwa [hki]
            · rwa [hkj]
            · exact hrest k hki hkj
          · intro h
            refine ⟨⟨by simpa using h i, by simpa [hij.symm] using h j⟩, fun k hki hkj => ?_⟩
            have := h k; rwa [ite_eq_right hki, ite_eq_right hkj] at this
        rw [heq, stdNormalPi,
          finPiProb_univ_pi _ _ (fun k => by
            split_ifs
            · exact hs1
            · exact hs2
            · exact (S k).property)]
        have hprod_eq : ∏ k : Fin n,
          stdNormalProb (if k = i then s1 else if k = j then s2 else (S k).val) =
            stdNormalProb s1 * stdNormalProb s2 * P_rest := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨hij.symm,
              Finset.mem_univ j⟩)]
          simp only [↓reduceIte, hij.symm, mul_assoc]
          congr 2
          refine Finset.prod_congr rfl fun k hk => ?_
          simp only [Finset.mem_erase] at hk
          rw [ite_eq_right hk.2.1, ite_eq_right hk.1]
        rw [hprod_eq, mul_comm (stdNormalProb s1 * stdNormalProb s2) P_rest, ← mul_assoc,
          ENNReal.inv_mul_cancel hPr0 hPr_nt, one_mul]
      have hmul := congrArg (P_rest * ·) hQeq
      dsimp only [Q] at hmul
      rw [← mul_assoc, ENNReal.mul_inv_cancel hPr0 hPr_nt, one_mul, mul_comm] at hmul
      exact hmul
  -- Now compare `B` and `A` using `hfact` and `prodProb_stdNormalProb_rot`!
  have hpre_eq : (givensMat n i j c s).mulVec ⁻¹' (Set.univ.pi fun k => (S k).val) =
      {x : Fin n → ℝ | (x i, x j) ∈ B ∧ ∀ k : Fin n, k ≠ i → k ≠ j → x k ∈ (S k).val} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_ofPred_eq, B, A, Set.mem_prod]
    constructor
    · intro h
      refine ⟨⟨?_, ?_⟩, fun k hki hkj => ?_⟩
      · have := h i; rwa [givensMat_mulVec hij c s x i, ite_eq_left rfl] at this
      · have :=
          h j; rwa [givensMat_mulVec hij c s x j, ite_eq_right hij.symm, ite_eq_left rfl] at this
      · have := h k; rwa [givensMat_mulVec hij c s x k, ite_eq_right hki, ite_eq_right hkj] at this
    · rintro ⟨⟨hi, hj⟩, hrest⟩ k
      rw [givensMat_mulVec hij c s x k]
      split_ifs with hki hkj
      · rwa [hki]
      · rwa [hkj]
      · exact hrest k hki hkj
  have hA_eq : (Set.univ.pi fun k : Fin n => (S k).val) =
      {x : Fin n → ℝ | (x i, x j) ∈ A ∧ ∀ k : Fin n, k ≠ i → k ≠ j → x k ∈ (S k).val} := by
    ext x; simp only [Set.mem_univ_pi, Set.mem_ofPred_eq, A, Set.mem_prod]
    constructor
    · intro h; exact ⟨⟨h i, h j⟩, fun k _ _ => h k⟩
    · rintro ⟨⟨hi, hj⟩, hrest⟩ k
      by_cases hki : k = i
      · rwa [hki]
      · by_cases hkj : k = j
        · rwa [hkj]
        · exact hrest k hki hkj
  rw [hpre_eq, hA_eq, hfact B hBm, hfact A hAm, prodProb_stdNormalProb_rot hcs hAm]

/-- Every Givens-generated orthogonal matrix preserves `stdNormalPi n`. -/
lemma stdNormalPi_givensGen {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : IsGivensGen G)
    {E : Set (Fin n → ℝ)} (hE : MeasurableSet E) :
    stdNormalPi n (G.mulVec ⁻¹' E) = stdNormalPi n E := by
  induction hG generalizing E with
  | one =>
    have hpre : (1 : Matrix (Fin n) (Fin n) ℝ).mulVec ⁻¹' E = E := by
      ext x; simp [Matrix.one_mulVec]
    rw [hpre]
  | flip i => exact stdNormalPi_coordFlip i hE
  | givens i j hij c s hcs => exact stdNormalPi_givens hij hcs hE
  | @mul A B _ _ ihA ihB =>
    have hpre : (A * B).mulVec ⁻¹' E = B.mulVec ⁻¹' (A.mulVec ⁻¹' E) := by
      ext x; simp [Matrix.mulVec_mulVec]
    rw [hpre, ihB (measurable_mulVec A hE), ihA hE]

/-- Lemma 3(1) (Standard Normal Orthonormal Projection Law):
If `Q : Matrix (Fin n) (Fin k) ℝ` has orthonormal columns (`Qᵀ * Q = 1`),
then `Qᵀ *ᵥ z ~ stdNormalPi k` whenever `z ~ stdNormalPi n`. -/
lemma stdNormalPi_orthonormal_proj : ∀ {n k : ℕ} (Q : Matrix (Fin n) (Fin k) ℝ),
    Q.transpose * Q = 1 →
    ∀ {E : Set (Fin k → ℝ)}, MeasurableSet E →
      stdNormalPi n ((fun z => Q.transpose.mulVec z) ⁻¹' E) = stdNormalPi k E := by
  intro n k
  induction k generalizing n with
  | zero =>
    intro Q _ E hE
    -- Both sides are `ProbMeas` on `Fin 0 → ℝ`, where `E = ∅` or `E = Set.univ`!
    by_cases hne : E.Nonempty
    · have huniv : E = Set.univ := by
        ext x; simp only [Set.mem_univ, iff_true]
        obtain ⟨y, hy⟩ := hne
        have : x = y := funext fun i => Fin.elim0 i
        rwa [this]
      rw [huniv, Set.preimage_univ, (stdNormalPi n).univ, (stdNormalPi 0).univ]
    · have hemp : E = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      rw [hemp, Set.preimage_empty, (stdNormalPi n).empty, (stdNormalPi 0).empty]
  | succ k ih =>
    intro Q hQ E hE
    -- Column 0 of `Q` has unit norm, forcing `n = m + 1`
    have hn_pos : 0 < n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      subst hn0
      have h00 := congrArg (fun M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ => M 0 0) hQ
      simp [Matrix.mul_apply] at h00
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn_pos)
    let v : Fin (m + 1) → ℝ := fun i => Q i 0
    have hv : ∑ i : Fin (m + 1), (v i) ^ 2 = 1 := by
      have h00 := congrArg (fun M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ => M 0 0) hQ
      simpa [v, Matrix.mul_apply, sq] using h00
    obtain ⟨G, hG, hG0, hGsucc⟩ := exists_givensGen_to_e0 v hv
    let M : Matrix (Fin (m + 1)) (Fin (k + 1)) ℝ := G * Q
    have hM_orth : M.transpose * M = 1 := by
      simp only [M, Matrix.transpose_mul]
      calc Q.transpose * G.transpose * (G * Q)
          = Q.transpose * ((G.transpose * G) * Q) := by simp [Matrix.mul_assoc]
        _ = Q.transpose * Q := by rw [hG.orth, Matrix.one_mul]
        _ = 1 := hQ
    have hM00 : M 0 0 = 1 := by
      have : M 0 0 = G.mulVec v 0 := rfl
      rw [this, hG0]
    have hMi0 : ∀ i : Fin m, M i.succ 0 = 0 := fun i => hGsucc i
    have hM0j : ∀ j : Fin k, M 0 j.succ = 0 := by
      intro j
      have h0j := congrArg (fun A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ => A 0 j.succ) hM_orth
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
        (Fin.succ_ne_zero j).symm, ↓reduceIte] at h0j
      rw [Fin.sum_univ_succ, hM00, one_mul] at h0j
      have hrest : ∑ i : Fin m, M i.succ 0 * M i.succ j.succ = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hMi0 i, zero_mul]
      linarith
    let Qsub : Matrix (Fin m) (Fin k) ℝ := fun i j => M i.succ j.succ
    have hQsub : Qsub.transpose * Qsub = 1 := by
      ext j₁ j₂
      have hij :=
        congrArg (fun A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ => A j₁.succ j₂.succ) hM_orth
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.succ_inj] at hij
      rw [Fin.sum_univ_succ, hM0j j₁, zero_mul, zero_add] at hij
      exact hij
    -- Replace `Qᵀ *ᵥ z` by `Mᵀ *ᵥ (G *ᵥ z)` using `stdNormalPi_givensGen`
    have hQM : ∀ z : Fin (m + 1) → ℝ, Q.transpose.mulVec z = M.transpose.mulVec (G.mulVec z) := by
      intro z
      simp only [M, Matrix.transpose_mul, Matrix.mulVec_mulVec]
      rw [Matrix.mul_assoc, hG.orth, Matrix.mul_one]
    have hpre1 : (fun z => Q.transpose.mulVec z) ⁻¹' E =
        G.mulVec ⁻¹' ((fun z => M.transpose.mulVec z) ⁻¹' E) := by
      ext z; simp [hQM]
    rw [hpre1, stdNormalPi_givensGen hG (measurable_mulVec M.transpose hE)]
    -- Now decompose `z = Fin.cons x₀ xs` via `stdNormalPi (m + 1)`
    have hMcons : ∀ (x₀ : ℝ) (xs : Fin m → ℝ),
        M.transpose.mulVec (Fin.cons x₀ xs) = Fin.cons x₀ (Qsub.transpose.mulVec xs) := by
      intro x₀ xs
      funext j
      refine Fin.cases ?_ (fun j' => ?_) j
      · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.cons_zero]
        rw [Fin.sum_univ_succ, hM00, one_mul, Fin.cons_zero]
        have hrest : ∑ i : Fin m, M i.succ 0 * (Fin.cons x₀ xs : Fin (m + 1) → ℝ) i.succ = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [hMi0 i, zero_mul]
        linarith
      · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.cons_succ]
        rw [Fin.sum_univ_succ, hM0j j', zero_mul, zero_add]
        rfl
    have hmap :
      (stdNormalPi (m + 1)).map (fun z => M.transpose.mulVec z) (measurable_mulVec M.transpose) E =
        stdNormalPi (k + 1) E := by
      refine ProbMeas.ext_of_piSystem generateFrom_univ_pi isPiSystem_univ_pi ?_ E hE
      rintro _ ⟨S, rfl⟩
      dsimp only
      conv_rhs =>
        rw [stdNormalPi, finPiProb_univ_pi _ (fun j => (S j).val) (fun j => (S j).property),
        Fin.prod_univ_succ]
      change prodProb stdNormalProb (stdNormalPi m)
        ((fun p : ℝ × (Fin m → ℝ) =>
          M.transpose.mulVec (Fin.cons p.1 p.2)) ⁻¹' Set.univ.pi fun j => (S j).val) = _
      have hpre2 :
        (fun p : ℝ × (Fin m → ℝ) =>
        M.transpose.mulVec (Fin.cons p.1 p.2)) ⁻¹' (Set.univ.pi fun j => (S j).val) =
          (S 0).val ×ˢ ((fun xs => Qsub.transpose.mulVec xs) ⁻¹' Set.univ.pi fun j : Fin k =>
            (S j.succ).val) := by
        ext ⟨x₀, xs⟩
        simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, hMcons]
        constructor
        · intro h; exact ⟨by simpa using h 0, fun j => by simpa using h j.succ⟩
        · rintro ⟨h0, hs⟩ j; exact Fin.cases (by simpa using h0) (fun j' => by simpa using hs j') j
      rw [hpre2, prodProb_prod stdNormalProb (stdNormalPi m) (S 0).property
        (measurable_mulVec Qsub.transpose (MeasurableSet.univ_pi fun j => (S j.succ).property)),
        ih Qsub hQsub (MeasurableSet.univ_pi fun j => (S j.succ).property),
        stdNormalPi, finPiProb_univ_pi _ (fun j => (S j.succ).val) (fun j => (S j.succ).property)]
    exact hmap

/-- Lemma 3(1) for `noiseProb n σ`: `Qᵀ *ᵥ ε ~ noiseProb k σ` whenever `Qᵀ * Q = 1`. -/
lemma noiseProb_orthonormal_proj {n k : ℕ} (σ : ℝ) (Q : Matrix (Fin n) (Fin k) ℝ)
    (hQ : Q.transpose * Q = 1) {E : Set (Fin k → ℝ)} (hE : MeasurableSet E) :
    noiseProb n σ ((fun ε => Q.transpose.mulVec ε) ⁻¹' E) = noiseProb k σ E := by
  rw [noiseProb_eq_map_scale n σ (measurable_mulVec Q.transpose hE),
    noiseProb_eq_map_scale k σ hE]
  change stdNormalPi n ((fun z => Q.transpose.mulVec (fun i => σ * z i)) ⁻¹' E) =
    stdNormalPi k ((fun z j => σ * z j) ⁻¹' E)
  have hcomm : ∀ z : Fin n → ℝ, Q.transpose.mulVec (fun i => σ * z i) =
      fun j => σ * (Q.transpose.mulVec z j) := by
    intro z; funext j
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hpre : (fun z => Q.transpose.mulVec (fun i => σ * z i)) ⁻¹' E =
      (fun z => Q.transpose.mulVec z) ⁻¹' ((fun w j => σ * w j) ⁻¹' E) := by
    ext z; simp [hcomm]
  rw [hpre]
  exact stdNormalPi_orthonormal_proj Q hQ
    ((measurable_pi_iff.mpr fun j => measurable_const_mul_real σ (measurable_pi_apply j)) hE)

/-! ## Section 7B: Lemma 3(2–4) — 1D Gaussian Tails, Laurent–Massart χ_r² Tail, and Localization
Bound -/

/-- Standard normal CDF `Φ(z) = P(Z ≤ z)` for `Z ~ N(0, 1)`. -/
noncomputable def stdNormalCDF (z : ℝ) : ℝ :=
  (stdNormalProb (Set.Iic z)).toReal

lemma stdNormalCDF_nonneg (z : ℝ) : 0 ≤ stdNormalCDF z :=
  ENNReal.toReal_nonneg

lemma stdNormalCDF_le_one (z : ℝ) : stdNormalCDF z ≤ 1 := by
  unfold stdNormalCDF
  calc (stdNormalProb (Set.Iic z)).toReal
      ≤ (1 : ℝ≥0∞).toReal :=
        ENNReal.toReal_mono ENNReal.one_ne_top (stdNormalProb.le_one (measurableSet_Iic_real z))
    _ = 1 := by simp

lemma stdNormalCDF_mono : Monotone stdNormalCDF := fun _ _ hab =>
  ENNReal.toReal_mono
    (ne_top_of_le_ne_top ENNReal.one_ne_top (stdNormalProb.le_one (measurableSet_Iic_real _)))
    (stdNormalProb.mono (measurableSet_Iic_real _) (measurableSet_Iic_real _)
      (Set.Iic_subset_Iic.mpr hab))

lemma stdNormalProb_Ici_eq_Iic_neg (a : ℝ) :
    stdNormalProb (Set.Ici a) = stdNormalProb (Set.Iic (-a)) := by
  have hpre : (fun x : ℝ => -x) ⁻¹' Set.Ici a = Set.Iic (-a) := by
    ext x; simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_Iic];
      constructor <;> intro h <;> linarith
  rw [← hpre, stdNormalProb_neg (measurableSet_Ici_real a)]

lemma stdNormalProb_Ioi_eq_Ici (a : ℝ) :
    stdNormalProb (Set.Ioi a) = stdNormalProb (Set.Ici a) := by
  have hu : Set.Ici a = Set.Ioi a ∪ {a} := by
    ext x; simp only [Set.mem_Ici, Set.mem_union, Set.mem_Ioi, Set.mem_singleton_iff]
    exact le_iff_lt_or_eq.trans (or_congr_right eq_comm)
  have hd : Disjoint (Set.Ioi a) ({a} : Set ℝ) := by
    rw [Set.disjoint_left]; intro x hx1 hx2
    simp only [Set.mem_Ioi] at hx1; simp only [Set.mem_singleton_iff] at hx2; linarith
  rw [hu,
    stdNormalProb.union_disjoint (measurableSet_Ioi_real a) (measurableSet_singleton_real a) hd,
    stdNormalProb_singleton a, add_zero]

lemma stdNormalProb_Ici_zero : stdNormalProb (Set.Ici (0 : ℝ)) = 2⁻¹ := by
  have hu : Set.Ioi (0 : ℝ) ∪ Set.Iic 0 = Set.univ := by
    ext x; simp only [Set.mem_union, Set.mem_Ioi, Set.mem_Iic, Set.mem_univ, iff_true];
      exact lt_or_ge 0 x
  have hd : Disjoint (Set.Ioi (0 : ℝ)) (Set.Iic 0) := by
    rw [Set.disjoint_left]; intro x hx1 hx2
    simp only [Set.mem_Ioi] at hx1; simp only [Set.mem_Iic] at hx2; linarith
  have hsum : stdNormalProb (Set.Ici (0 : ℝ)) + stdNormalProb (Set.Ici (0 : ℝ)) = 1 := by
    calc stdNormalProb (Set.Ici (0 : ℝ)) + stdNormalProb (Set.Ici (0 : ℝ))
        = stdNormalProb (Set.Ioi (0 : ℝ)) + stdNormalProb (Set.Iic (0 : ℝ)) := by
          rw [stdNormalProb_Ioi_eq_Ici 0, stdNormalProb_Ici_eq_Iic_neg 0, neg_zero]
      _ = stdNormalProb (Set.Ioi (0 : ℝ) ∪ Set.Iic 0) :=
          (stdNormalProb.union_disjoint (measurableSet_Ioi_real 0) (measurableSet_Iic_real 0)
            hd).symm
      _ = 1 := by rw [hu, stdNormalProb.univ]
  have h2 : (2 : ℝ≥0∞) * stdNormalProb (Set.Ici (0 : ℝ)) = 1 := by rw [two_mul]; exact hsum
  calc stdNormalProb (Set.Ici (0 : ℝ))
      = 2⁻¹ * (2 * stdNormalProb (Set.Ici (0 : ℝ))) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    _ = 2⁻¹ := by rw [h2, mul_one]

lemma normalProb_singleton {σ : ℝ} (hσ : 0 < σ) (a : ℝ) : normalProb σ {a} = 0 := by
  change stdNormalProb ((fun z => σ * z) ⁻¹' {a}) = 0
  have hpre : (fun z : ℝ => σ * z) ⁻¹' {a} = {a / σ} := by
    ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h => by field_simp [ne_of_gt hσ]; linarith, fun h =>
      by rw [h]; field_simp [ne_of_gt hσ]⟩
  rw [hpre, stdNormalProb_singleton]

lemma normalProb_Ici {σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    normalProb σ (Set.Ici c) = stdNormalProb (Set.Iic (-c / σ)) := by
  change stdNormalProb ((fun z => σ * z) ⁻¹' Set.Ici c) = _
  have hpre : (fun z : ℝ => σ * z) ⁻¹' Set.Ici c = Set.Ici (c / σ) := by
    ext z; simp only [Set.mem_preimage, Set.mem_Ici]
    exact ⟨fun h => (div_le_iff₀ hσ).mpr (by
      linarith), fun h => by have := (div_le_iff₀ hσ).mp h; linarith⟩
  rw [hpre, stdNormalProb_Ici_eq_Iic_neg, neg_div]

lemma normalProb_Ioi {σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    normalProb σ (Set.Ioi c) = stdNormalProb (Set.Iic (-c / σ)) := by
  change stdNormalProb ((fun z => σ * z) ⁻¹' Set.Ioi c) = _
  have hpre : (fun z : ℝ => σ * z) ⁻¹' Set.Ioi c = Set.Ioi (c / σ) := by
    ext z; simp only [Set.mem_preimage, Set.mem_Ioi]
    exact ⟨fun h => (div_lt_iff₀ hσ).mpr (by
      linarith), fun h => by have := (div_lt_iff₀ hσ).mp h; linarith⟩
  rw [hpre, stdNormalProb_Ioi_eq_Ici, stdNormalProb_Ici_eq_Iic_neg, neg_div]

lemma normalProb_Iic {σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    normalProb σ (Set.Iic c) = stdNormalProb (Set.Iic (c / σ)) := by
  change stdNormalProb ((fun z => σ * z) ⁻¹' Set.Iic c) = _
  have hpre : (fun z : ℝ => σ * z) ⁻¹' Set.Iic c = Set.Iic (c / σ) := by
    ext z; simp only [Set.mem_preimage, Set.mem_Iic]
    exact ⟨fun h => (le_div_iff₀ hσ).mpr (by
      linarith), fun h => by have := (le_div_iff₀ hσ).mp h; linarith⟩
  rw [hpre]

lemma normalProb_Ioo {σ : ℝ} (hσ : 0 < σ) (a b : ℝ) :
    normalProb σ (Set.Ioo a b) = stdNormalProb (Set.Ioo (a / σ) (b / σ)) := by
  change stdNormalProb ((fun z => σ * z) ⁻¹' Set.Ioo a b) = _
  have hpre : (fun z : ℝ => σ * z) ⁻¹' Set.Ioo a b = Set.Ioo (a / σ) (b / σ) := by
    ext z; simp only [Set.mem_preimage, Set.mem_Ioo]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(div_lt_iff₀ hσ).mpr (by linarith), (lt_div_iff₀ hσ).mpr (by linarith)⟩
    · rintro ⟨h1, h2⟩
      have ha := (div_lt_iff₀ hσ).mp h1
      have hb := (lt_div_iff₀ hσ).mp h2
      exact ⟨by linarith, by linarith⟩
  rw [hpre]


end SolveAll.LinearSubspaceFiniteSampleFWERPower

end

end Papers.subspace_detection_fwer
