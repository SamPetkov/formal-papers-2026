module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Unconditional Impossibility of Consistent and Everywhere-Nontrivial
Goodness-of-Fit Testing for the Hüsler–Reiss Domain of Attraction",
Hexagon 2612.00918v1 (1 December 2026), https://hexagonmath.org/2612.00918v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/hr-gof-lean/tree/db7115ccf2bdbad16c307770f93df95fb476e4e5
-/

public import Papers.hr_gof.Part04

/-!
# Unconditional Impossibility of Consistent and Everywhere-Nontrivial Goodness-of-Fit Testing for
the Hüsler–Reiss Domain of Attraction (Part 5)

Part 5 of 13 of the Lean 4 formalization of Hexagon `2612.00918v1`.
-/

namespace Papers.hr_gof

@[expose] public section

open Filter Topology Matrix Set
open scoped ENNReal NNReal BigOperators Function
namespace SolveAll.HuslerReissDomainGoodnessOfFit
section MeasuresAndInvariance
open SubProbMeasure
section CaratheodoryCDF

lemma isCarat_iUnion_disjoint {F : ℝ → ℝ} (hmono : Monotone F)
    (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 1))
    {f : ℕ → Set ℝ} (hf : ∀ n, IsCarat F (f n)) (hdisj : Pairwise (Disjoint on f)) :
    IsCarat F (⋃ n, f n) ∧ HasSum (fun n => cdfOuter F (f n)) (cdfOuter F (⋃ n, f n)) := by
  have hsum_T : ∀ T : Set ℝ, Summable (fun n => cdfOuter F (T ∩ f n)) ∧
      (∑' n, cdfOuter F (T ∩ f n)) + cdfOuter F (T \ ⋃ n, f n) ≤ cdfOuter F T := by
    intro T
    have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N, cdfOuter F (T ∩ f k) + cdfOuter F (T \ ⋃ n, f n) ≤
        cdfOuter F T := fun N => by
      obtain ⟨hCN, haddN⟩ := isCarat_finset_biUnion_add hmono hbot htop hf hdisj N T
      have hsub : T \ (⋃ n, f n) ⊆ T \ (⋃ k ∈ Finset.range N, f k) := by
        intro x ⟨hxT, hnot⟩
        exact ⟨hxT, fun h => hnot (by
          simp only [Set.mem_iUnion, Finset.mem_range] at h
          obtain ⟨k, _, hxk⟩ := h; exact Set.mem_iUnion.mpr ⟨k, hxk⟩)⟩
      have hle := cdfOuter_mono hmono hbot htop hsub
      have hsplit := hCN T
      linarith
    have hbdd : ∀ N : ℕ, ∑ k ∈ Finset.range N, cdfOuter F (T ∩ f k) ≤ cdfOuter F T := fun N => by
      linarith [hpart N, cdfOuter_nonneg hmono hbot htop (T \ ⋃ n, f n)]
    obtain ⟨hsumm, _⟩ := summable_of_nonneg_bdd_range
      (fun n => cdfOuter_nonneg hmono hbot htop _) hbdd
    refine ⟨hsumm, ?_⟩
    have ht := hsumm.hasSum.tendsto_sum_nat.add_const (cdfOuter F (T \ ⋃ n, f n))
    exact le_of_tendsto ht (Eventually.of_forall hpart)
  have hcarat : IsCarat F (⋃ n, f n) := by
    rw [isCarat_iff hmono hbot htop]
    intro T
    obtain ⟨hsumm, hleT⟩ := hsum_T T
    have hsub : cdfOuter F (T ∩ ⋃ n, f n) ≤ ∑' n, cdfOuter F (T ∩ f n) := by
      have hu : T ∩ (⋃ n, f n) = ⋃ n, (T ∩ f n) := Set.inter_iUnion _ _
      rw [hu]
      exact cdfOuter_iUnion_le hmono hbot htop hsumm.hasSum
    linarith
  have hhas : HasSum (fun n => cdfOuter F (f n)) (cdfOuter F (⋃ n, f n)) := by
    obtain ⟨hsumm, hleU⟩ := hsum_T (⋃ n, f n)
    have heq_f : ∀ n, (⋃ k, f k) ∩ f n = f n := fun n =>
      Set.inter_eq_right.mpr (Set.subset_iUnion f n)
    simp_rw [heq_f] at hsumm hleU
    have hdiff0 : cdfOuter F ((⋃ n, f n) \ ⋃ n, f n) = 0 := by
      rw [Set.sdiff_self]; exact cdfOuter_empty hmono hbot htop
    rw [hdiff0, add_zero] at hleU
    have hgeU := cdfOuter_iUnion_le hmono hbot htop hsumm.hasSum
    have heq : (∑' n, cdfOuter F (f n)) = cdfOuter F (⋃ n, f n) := le_antisymm hleU hgeU
    rw [← heq]; exact hsumm.hasSum
  exact ⟨hcarat, hhas⟩

lemma isCarat_iUnion {F : ℝ → ℝ} (hmono : Monotone F)
    (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 1))
    {f : ℕ → Set ℝ} (hf : ∀ n, IsCarat F (f n)) : IsCarat F (⋃ n, f n) := by
  let g : ℕ → Set ℝ := fun n => f n \ ⋃ k ∈ Finset.range n, f k
  have hfin : ∀ N : ℕ, IsCarat F (⋃ k ∈ Finset.range N, f k) := fun N => by
    induction N with
    | zero => simpa using isCarat_empty hmono hbot htop
    | succ N ih =>
      have hu : (⋃ k ∈ Finset.range (N + 1), f k) = (⋃ k ∈ Finset.range N, f k) ∪ f N := by
        ext x; simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_union]
        constructor
        · rintro ⟨k, hk, hxk⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
          · exact Or.inl ⟨k, hlt, hxk⟩
          · exact Or.inr hxk
        · rintro (⟨k, hk, hxk⟩ | hxN)
          · exact ⟨k, Nat.lt_succ_of_lt hk, hxk⟩
          · exact ⟨N, Nat.lt_succ_self N, hxN⟩
      rw [hu]; exact isCarat_union hmono hbot htop ih (hf N)
  have hg : ∀ n, IsCarat F (g n) := fun n => isCarat_diff hmono hbot htop (hf n) (hfin n)
  have hdisj : Pairwise (Disjoint on g) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (by omega)).symm
    change Disjoint _ _
    rw [Set.disjoint_left]
    intro x hxi hxj
    exact hxj.2 (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hlt, hxi.1⟩)
  have hu : (⋃ n, f n) = ⋃ n, g n := by
    ext x; simp only [Set.mem_iUnion]
    constructor
    · intro h
      classical
      refine ⟨Nat.find h, Nat.find_spec h, ?_⟩
      simp only [Set.mem_iUnion, Finset.mem_range, not_exists]
      intro k hk hxk
      exact Nat.find_min h hk hxk
    · rintro ⟨n, hxn⟩; exact ⟨n, hxn.1⟩
  rw [hu]
  exact (isCarat_iUnion_disjoint hmono hbot htop hg hdisj).1

/-- Every half-line `Set.Iic c` is Carathéodory measurable for `cdfOuter F`. -/
lemma isCarat_Iic {F : ℝ → ℝ} (hmono : Monotone F)
    (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 1)) (c : ℝ) :
    IsCarat F (Set.Iic c) := by
  rw [isCarat_iff hmono hbot htop]
  intro T
  refine le_csInf ⟨1, cdfCoverSums_one_mem hmono hbot htop T⟩ ?_
  rintro r ⟨a, b, hcov, hr⟩
  let u : ℕ → ℝ := fun n => max 0 (F (min (b n) c) - F (a n))
  let v : ℕ → ℝ := fun n => max 0 (F (b n) - F (max (a n) c))
  have huv : ∀ n, u n + v n = max 0 (F (b n) - F (a n)) := fun n => by
    simp only [u, v]
    rcases le_total (b n) (a n) with hba | hab
    · have h1 : F (min (b n) c) - F (a n) ≤ 0 :=
        sub_nonpos.mpr (hmono (le_trans (min_le_left _ _) hba))
      have h2 : F (b n) - F (max (a n) c) ≤ 0 :=
        sub_nonpos.mpr (hmono (le_trans hba (le_max_left _ _)))
      have h3 : F (b n) - F (a n) ≤ 0 := sub_nonpos.mpr (hmono hba)
      rw [max_eq_left h1, max_eq_left h2, max_eq_left h3, add_zero]
    · rcases le_total (b n) c with hbc | hcb
      · rw [min_eq_left hbc]
        have h2 : F (b n) - F (max (a n) c) ≤ 0 :=
          sub_nonpos.mpr (hmono (le_trans hbc (le_max_right _ _)))
        rw [max_eq_left h2, add_zero]
      · rcases le_total c (a n) with hca | hac
        · rw [max_eq_left hca]
          have h1 : F (min (b n) c) - F (a n) ≤ 0 :=
            sub_nonpos.mpr (hmono (le_trans (min_le_right _ _) hca))
          rw [max_eq_left h1, zero_add]
        · rw [min_eq_right hcb, max_eq_right hac]
          have h1 : 0 ≤ F c - F (a n) := sub_nonneg.mpr (hmono hac)
          have h2 : 0 ≤ F (b n) - F c := sub_nonneg.mpr (hmono hcb)
          have h3 : 0 ≤ F (b n) - F (a n) := sub_nonneg.mpr (hmono hab)
          rw [max_eq_right h1, max_eq_right h2, max_eq_right h3]
          ring
  have hu_summ : Summable u :=
    Summable.of_nonneg_of_le (fun n => le_max_left _ _)
      (fun n => by linarith [huv n, le_max_left (0 : ℝ) (F (b n) - F (max (a n) c))]) hr.summable
  have hv_summ : Summable v :=
    Summable.of_nonneg_of_le (fun n => le_max_left _ _)
      (fun n => by linarith [huv n, le_max_left (0 : ℝ) (F (min (b n) c) - F (a n))]) hr.summable
  have hcov1 : T ∩ Set.Iic c ⊆ ⋃ n, Set.Ioc (a n) (min (b n) c) := by
    rintro x ⟨hxT, hxc⟩
    obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp (hcov hxT)
    exact Set.mem_iUnion.mpr ⟨n, hxn.1, le_min hxn.2 hxc⟩
  have hcov2 : T \ Set.Iic c ⊆ ⋃ n, Set.Ioc (max (a n) c) (b n) := by
    rintro x ⟨hxT, hxc⟩
    obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp (hcov hxT)
    have hcx : c < x := not_le.mp hxc
    exact Set.mem_iUnion.mpr ⟨n, max_lt hxn.1 hcx, hxn.2⟩
  have h1 : cdfOuter F (T ∩ Set.Iic c) ≤ ∑' n, u n :=
    csInf_le (cdfCoverSums_bddBelow F _) ⟨a, fun n => min (b n) c, hcov1, hu_summ.hasSum⟩
  have h2 : cdfOuter F (T \ Set.Iic c) ≤ ∑' n, v n :=
    csInf_le (cdfCoverSums_bddBelow F _) ⟨fun n => max (a n) c, b, hcov2, hv_summ.hasSum⟩
  have hsum_eq : (∑' n, u n) + (∑' n, v n) = r := by
    have hadd := hu_summ.hasSum.add hv_summ.hasSum
    have heq : (fun n => u n + v n) = fun n => max 0 (F (b n) - F (a n)) := funext huv
    rw [heq] at hadd
    exact hadd.unique hr
  linarith

/-- Every Borel measurable set on `ℝ` is Carathéodory measurable for `cdfOuter F`. -/
lemma isCarat_of_measurableSet {F : ℝ → ℝ} (hmono : Monotone F)
    (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 1))
    {s : Set ℝ} (hs : MeasurableSet s) : IsCarat F s := by
  rw [borelReal_eq_generateFrom_Iic] at hs
  induction hs with
  | basic u hu =>
    rcases hu with ⟨c, rfl⟩
    exact isCarat_Iic hmono hbot htop c
  | empty => exact isCarat_empty hmono hbot htop
  | compl u _ ih => exact isCarat_compl ih
  | iUnion f _ ih => exact isCarat_iUnion hmono hbot htop ih

/-- Finite open-interval covering inequality used in Heine-Borel lower bound for `cdfOuter`. -/
lemma cdf_finset_cover_le {F : ℝ → ℝ} (hmono : Monotone F)
    (c d : ℕ → ℝ) (S : Finset ℕ) :
    ∀ x y : ℝ, x ≤ y → Set.Icc x y ⊆ ⋃ n ∈ S, Set.Ioo (c n) (d n) →
      F y - F x ≤ ∑ n ∈ S, max 0 (F (d n) - F (c n)) := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | ind m ih =>
    intro x y hxy hcov
    have hxmem : x ∈ ⋃ n ∈ S, Set.Ioo (c n) (d n) := hcov ⟨le_rfl, hxy⟩
    simp only [Set.mem_iUnion] at hxmem
    obtain ⟨k, hkS, hcx, hxd⟩ := hxmem
    rcases le_total y (d k) with hyd | hdy
    · have hle : F y - F x ≤ max 0 (F (d k) - F (c k)) :=
        le_trans (sub_le_sub (hmono hyd) (hmono hcx.le)) (le_max_right _ _)
      exact le_trans hle (Finset.single_le_sum (f :=
        fun n => max 0 (F (d n) - F (c n))) (fun n _ => le_max_left _ _) hkS)
    · have hsub : Set.Icc (d k) y ⊆ ⋃ n ∈ S.erase k, Set.Ioo (c n) (d n) := by
        intro z hz
        have hzmem : z ∈ ⋃ n ∈ S, Set.Ioo (c n) (d n) := hcov ⟨le_trans hxd.le hz.1, hz.2⟩
        simp only [Set.mem_iUnion] at hzmem ⊢
        obtain ⟨n, hnS, hcn, hnd⟩ := hzmem
        have hnk : n ≠ k := by rintro rfl; linarith [hz.1]
        exact ⟨n, Finset.mem_erase.mpr ⟨hnk, hnS⟩, hcn, hnd⟩
      have hcard_lt : (S.erase k).card < m := by
        rw [← hcard]; exact Finset.card_erase_lt_of_mem hkS
      have hrec := ih _ hcard_lt (S.erase k) rfl (d k) y hdy hsub
      have hstep : F (d k) - F x ≤ max 0 (F (d k) - F (c k)) :=
        le_trans (sub_le_sub_left (hmono hcx.le) _) (le_max_right _ _)
      rw [← Finset.add_sum_erase S (fun n => max 0 (F (d n) - F (c n))) hkS]
      linarith

/-- Exact outer measure of half-open intervals `Ioc a b`: `cdfOuter F (Ioc a b) = F b - F a`. -/
lemma cdfOuter_Ioc {F : ℝ → ℝ} (hmono : Monotone F) (hcont : Continuous F)
    (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 1))
    {a b : ℝ} (hab : a ≤ b) :
    cdfOuter F (Set.Ioc a b) = F b - F a := by
  apply le_antisymm
  · -- Upper bound: single interval cover
    let c : ℕ → ℝ := fun n => match n with | 0 => a | _ => 0
    let d : ℕ → ℝ := fun n => match n with | 0 => b | _ => 0
    have hcov : Set.Ioc a b ⊆ ⋃ n, Set.Ioc (c n) (d n) := fun x hx => Set.mem_iUnion.mpr ⟨0, hx⟩
    have hsum : HasSum (fun n => max 0 (F (d n) - F (c n))) (F b - F a) := by
      have hfin : HasSum (fun n => max 0 (F (d n) - F (c n)))
          (∑ n ∈ Finset.range 1, max 0 (F (d n) - F (c n))) := by
        apply hasSum_sum_of_ne_finset_zero
        intro n hn
        have hne : n ≠ 0 := by intro h; subst h; simp at hn
        cases n with | zero => exact (hne rfl).elim | succ _ => simp [c, d]
      simpa [c, d, max_eq_right (sub_nonneg.mpr (hmono hab))] using hfin
    exact csInf_le (cdfCoverSums_bddBelow F _) ⟨c, d, hcov, hsum⟩
  · -- Lower bound via Heine-Borel compactness
    by_cases hba : b = a
    · subst hba; rw [sub_self]; exact cdfOuter_nonneg hmono hbot htop _
    have hab_lt : a < b := lt_of_le_of_ne hab (Ne.symm hba)
    refine le_csInf ⟨1, cdfCoverSums_one_mem hmono hbot htop _⟩ ?_
    rintro r ⟨c, d, hcov, hr⟩
    refine le_of_forall_pos_le_add fun ε hε => ?_
    -- Pick a' ∈ (a, b] with F a' - F a < ε / 2
    obtain ⟨δa, hδa, hFa⟩ := Metric.continuous_iff.mp hcont a (ε / 2) (by linarith)
    let a' := min b (a + δa / 2)
    have ha_lt : a < a' := lt_min hab_lt (by linarith)
    have ha'_le : a' ≤ b := min_le_left _ _
    have hFa' : F a' - F a < ε / 2 := by
      have hd : dist a' a < δa := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ha_lt)]
        have : a' ≤ a + δa / 2 := min_le_right _ _
        linarith
      have := hFa a' hd
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hmono ha_lt.le))] at this
      exact this
    -- For each n, pick d' n > d n with F (d' n) - F (d n) < ε * (1/2)^(n+2)
    have hd'_ex : ∀ n : ℕ, ∃ y : ℝ, d n < y ∧ F y - F (d n) < ε * (1 / 2 : ℝ) ^ (n + 2) := by
      intro n
      obtain ⟨δn, hδn, hFn⟩ := Metric.continuous_iff.mp hcont (d n) (ε * (1 / 2 : ℝ) ^ (n + 2)) (by
        positivity)
      refine ⟨d n + δn / 2, by linarith, ?_⟩
      have hd : dist (d n + δn / 2) (d n) < δn := by
        rw [Real.dist_eq, show d n + δn / 2 - d n = δn / 2 by ring, abs_of_pos (by linarith)]
        linarith
      have := hFn (d n + δn / 2) hd
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hmono (by linarith)))] at this
      exact this
    choose d' hd'_gt hFd' using hd'_ex
    have hcov_open : Set.Icc a' b ⊆ ⋃ n, Set.Ioo (c n) (d' n) := by
      intro x hx
      have hx_ioc : x ∈ Set.Ioc a b := ⟨lt_of_lt_of_le ha_lt hx.1, hx.2⟩
      obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp (hcov hx_ioc)
      exact Set.mem_iUnion.mpr ⟨n, hxn.1, lt_of_le_of_lt hxn.2 (hd'_gt n)⟩
    obtain ⟨S, hS⟩ := isCompact_Icc.elim_finite_subcover (fun n => Set.Ioo (c n) (d' n))
      (fun n => isOpen_Ioo) hcov_open
    have hfin := cdf_finset_cover_le hmono c d' S a' b ha'_le hS
    have hterm : ∀ n : ℕ, max 0 (F (d' n) - F (c n)) ≤
        max 0 (F (d n) - F (c n)) + ε * (1 / 2 : ℝ) ^ (n + 2) := fun n => by
      have hpos : 0 ≤ ε * (1 / 2 : ℝ) ^ (n + 2) := by positivity
      have h1 : F (d' n) - F (c n) ≤ F (d n) - F (c n) + ε * (1 / 2 : ℝ) ^ (n + 2) := by
        linarith [hFd' n]
      exact max_le (by linarith [le_max_left (0 : ℝ) (F (d n) - F (c n))])
        (by linarith [le_max_right (0 : ℝ) (F (d n) - F (c n))])
    have hgeom : HasSum (fun n : ℕ => ε * (1 / 2 : ℝ) ^ (n + 2)) (ε / 2) := by
      have h1 := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by
        norm_num : (1 / 2 : ℝ) < 1)
      have h2 : (1 - (1 / 2 : ℝ))⁻¹ = 2 := by norm_num
      rw [h2] at h1
      have h3 : (fun n : ℕ => ε * (1 / 2 : ℝ) ^ (n + 2)) = fun n => (ε / 4) * (1 / 2 : ℝ) ^ n := by
        ext n; rw [pow_add]; ring
      rw [h3]
      have h4 := h1.mul_left (ε / 4)
      have h5 : ε / 4 * 2 = ε / 2 := by ring
      rwa [h5] at h4
    have hS_sum : ∑ n ∈ S, max 0 (F (d' n) - F (c n)) ≤ r + ε / 2 := by
      calc ∑ n ∈ S, max 0 (F (d' n) - F (c n))
          ≤ ∑ n ∈ S, (max 0 (F (d n) - F (c n)) + ε * (1 / 2 : ℝ) ^ (n + 2)) :=
            Finset.sum_le_sum fun n _ => hterm n
        _ = (∑ n ∈ S, max 0 (F (d n) - F (c n))) + ∑ n ∈ S, ε * (1 / 2 : ℝ) ^ (n + 2) :=
            Finset.sum_add_distrib
        _ ≤ r + ε / 2 :=
            add_le_add (hasSum_finset_sum_le hr (fun _ => le_max_left _ _) S)
              (hasSum_finset_sum_le hgeom (fun _ => by positivity) S)
    linarith

/-- Probability measure on `(ℝ, borelReal)` constructed from a continuous CDF `F`. -/
noncomputable def probMeasureOfCDF (F : ℝ → ℝ) (hmono : Monotone F) (_hcont : Continuous F)
    (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 1)) : SubProbMeasure ℝ where
  prob := cdfOuter F
  prob_nonneg s := cdfOuter_nonneg hmono hbot htop s
  prob_univ_le_one := cdfOuter_le_one hmono hbot htop Set.univ
  prob_empty := cdfOuter_empty hmono hbot htop
  prob_mono _ _ _ _ hst := cdfOuter_mono hmono hbot htop hst
  prob_iUnion _ hf hdisj :=
    (isCarat_iUnion_disjoint hmono hbot htop
      (fun n => isCarat_of_measurableSet hmono hbot htop (hf n)) hdisj).2

lemma probMeasureOfCDF_Ioc {F : ℝ → ℝ} (hmono : Monotone F) (hcont : Continuous F)
    (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 1))
    {a b : ℝ} (hab : a ≤ b) :
    (probMeasureOfCDF F hmono hcont hbot htop).prob (Set.Ioc a b) = F b - F a :=
  cdfOuter_Ioc hmono hcont hbot htop hab

lemma probMeasureOfCDF_Iic {F : ℝ → ℝ} (hmono : Monotone F) (hcont : Continuous F)
    (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 1)) (x : ℝ) :
    (probMeasureOfCDF F hmono hcont hbot htop).prob (Set.Iic x) = F x := by
  let μ := probMeasureOfCDF F hmono hcont hbot htop
  have hu : Set.Iic x = ⋃ n : ℕ, Set.Ioc (x - (n : ℝ) - 1) x := by
    ext t; simp only [Set.mem_Iic, Set.mem_iUnion, Set.mem_Ioc]
    constructor
    · intro htx
      obtain ⟨n, hn⟩ := exists_nat_gt (x - t)
      exact ⟨n, by linarith, htx⟩
    · rintro ⟨_, _, htx⟩; exact htx
  have hmono_s : Monotone (fun n : ℕ => Set.Ioc (x - (n : ℝ) - 1) x) := by
    intro i j hij t ht
    have hij' : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    exact ⟨by linarith [ht.1], ht.2⟩
  have h1 := μ.prob_tendsto_iUnion_mono (fun n => measurableSet_Ioc_real _ _) hmono_s
  rw [← hu] at h1
  have h2 : Tendsto (fun n : ℕ => F x - F (x - (n : ℝ) - 1)) atTop (𝓝 (F x)) := by
    have ht_arg : Tendsto (fun n : ℕ => x - (n : ℝ) - 1) atTop atBot := by
      rw [tendsto_atBot]
      intro M
      obtain ⟨N, hN⟩ := exists_nat_gt (x - M - 1)
      refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
      have : x - M - 1 < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hn)
      linarith
    simpa using (tendsto_const_nhds (x := F x)).sub (hbot.comp ht_arg)
  have hcongr : ∀ n : ℕ, μ.prob (Set.Ioc (x - (n : ℝ) - 1) x) = F x - F (x - (n : ℝ) - 1) :=
    fun n =>
    probMeasureOfCDF_Ioc hmono hcont hbot htop (by linarith [Nat.cast_nonneg (α := ℝ) n])
  exact tendsto_nhds_unique h1 (h2.congr fun n => (hcongr n).symm)

lemma probMeasureOfCDF_univ {F : ℝ → ℝ} (hmono : Monotone F) (hcont : Continuous F)
    (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 1)) :
    (probMeasureOfCDF F hmono hcont hbot htop).prob Set.univ = 1 := by
  let μ := probMeasureOfCDF F hmono hcont hbot htop
  have hu : (Set.univ : Set ℝ) = ⋃ n : ℕ, Set.Iic (n : ℝ) := by
    ext x; simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_Iic, true_iff]
    obtain ⟨n, hn⟩ := exists_nat_gt x; exact ⟨n, hn.le⟩
  have hmono_s : Monotone (fun n : ℕ => Set.Iic (n : ℝ)) := by
    intro i j hij x hx
    change x ≤ (j : ℝ)
    exact le_trans (show x ≤ (i : ℝ) from hx) (Nat.cast_le.mpr hij)
  have h1 := μ.prob_tendsto_iUnion_mono (fun n => measurableSet_Iic_real _) hmono_s
  rw [← hu] at h1
  have h2 : Tendsto (fun n : ℕ => F (n : ℝ)) atTop (𝓝 1) := htop.comp tendsto_natCast_atTop_atTop
  exact tendsto_nhds_unique h1 (h2.congr fun n =>
    (probMeasureOfCDF_Iic hmono hcont hbot htop (n : ℝ)).symm)

lemma probMeasureOfCDF_Ioi {F : ℝ → ℝ} (hmono : Monotone F) (hcont : Continuous F)
    (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 1)) (x : ℝ) :
    (probMeasureOfCDF F hmono hcont hbot htop).prob (Set.Ioi x) = 1 - F x := by
  have heq : Set.Ioi x = (Set.Iic x)ᶜ := by ext t; simp
  rw [heq, (probMeasureOfCDF F hmono hcont hbot htop).prob_compl (measurableSet_Iic_real x),
    probMeasureOfCDF_univ, probMeasureOfCDF_Iic]

lemma probMeasureOfCDF_singleton {F : ℝ → ℝ} (hmono : Monotone F) (hcont : Continuous F)
    (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 1)) (x : ℝ) :
    (probMeasureOfCDF F hmono hcont hbot htop).prob {x} = 0 := by
  let μ := probMeasureOfCDF F hmono hcont hbot htop
  have hi : ({x} : Set ℝ) = ⋂ n : ℕ, Set.Ioc (x - 1 / ((n : ℝ) + 1)) x := by
    ext t; simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_Ioc]
    constructor
    · rintro rfl n; exact ⟨by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity], le_rfl⟩
    · intro h
      apply le_antisymm (h 0).2
      by_contra hlt; push Not at hlt
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (x - t))
      have hpos : 0 < x - t := sub_pos.mpr hlt
      have hinv : 1 / ((n : ℝ) + 1) < x - t := by
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hpos).mp (by linarith : 1 / (x - t) < (n : ℝ) + 1)
        linarith
      linarith [(h n).1]
  have hanti : Antitone (fun n : ℕ => Set.Ioc (x - 1 / ((n : ℝ) + 1)) x) := by
    intro i j hij t ht
    have hle : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (add_le_add (Nat.cast_le.mpr hij) le_rfl)
    exact ⟨by linarith [ht.1], ht.2⟩
  have h1 := μ.prob_tendsto_iInter_anti (fun n => measurableSet_Ioc_real _ _) hanti
  rw [← hi] at h1
  have harg : Tendsto (fun n : ℕ => x - 1 / ((n : ℝ) + 1)) atTop (𝓝 x) := by
    have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using (tendsto_const_nhds (x := x)).sub h0
  have h2 : Tendsto (fun n : ℕ => F x - F (x - 1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := F x)).sub (hcont.continuousAt.tendsto.comp harg)
  exact tendsto_nhds_unique h1 (h2.congr fun n =>
    (probMeasureOfCDF_Ioc hmono hcont hbot htop (by
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])).symm)

lemma probMeasureOfCDF_Ioo {F : ℝ → ℝ} (hmono : Monotone F) (hcont : Continuous F)
    (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 1))
    {a b : ℝ} (hab : a ≤ b) :
    (probMeasureOfCDF F hmono hcont hbot htop).prob (Set.Ioo a b) = F b - F a := by
  by_cases hba : b = a
  · subst hba; simp [(probMeasureOfCDF F hmono hcont hbot htop).prob_empty]
  have hab_lt : a < b := lt_of_le_of_ne hab (Ne.symm hba)
  have hdiff : Set.Ioo a b = Set.Ioc a b \ {b} := by
    ext x; simp only [Set.mem_Ioo, Set.mem_sdiff, Set.mem_Ioc, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.le⟩, h2.ne⟩
    · rintro ⟨⟨h1, h2⟩, hne⟩; exact ⟨h1, lt_of_le_of_ne h2 hne⟩
  rw [hdiff, (probMeasureOfCDF F hmono hcont hbot htop).prob_diff
      (measurableSet_Ioc_real a b) (measurableSet_singleton_real b) (by
        intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact ⟨hab_lt, le_rfl⟩),
    probMeasureOfCDF_Ioc hmono hcont hbot htop hab, probMeasureOfCDF_singleton, sub_zero]

lemma probMeasureOfCDF_Iio {F : ℝ → ℝ} (hmono : Monotone F) (hcont : Continuous F)
    (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 1)) (x : ℝ) :
    (probMeasureOfCDF F hmono hcont hbot htop).prob (Set.Iio x) = F x := by
  have hdiff : Set.Iio x = Set.Iic x \ {x} := by
    ext t; simp only [Set.mem_Iio, Set.mem_sdiff, Set.mem_Iic, Set.mem_singleton_iff]
    constructor
    · intro h; exact ⟨h.le, h.ne⟩
    · rintro ⟨h1, h2⟩; exact lt_of_le_of_ne h1 h2
  rw [hdiff, (probMeasureOfCDF F hmono hcont hbot htop).prob_diff
      (measurableSet_Iic_real x) (measurableSet_singleton_real x) (by simp),
    probMeasureOfCDF_Iic, probMeasureOfCDF_singleton, sub_zero]

lemma probMeasureOfCDF_Ici {F : ℝ → ℝ} (hmono : Monotone F) (hcont : Continuous F)
    (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 1)) (x : ℝ) :
    (probMeasureOfCDF F hmono hcont hbot htop).prob (Set.Ici x) = 1 - F x := by
  have hcompl : Set.Ici x = (Set.Iio x)ᶜ := by ext t; simp
  rw [hcompl, (probMeasureOfCDF F hmono hcont hbot htop).prob_compl (measurableSet_Iio_real x),
    probMeasureOfCDF_univ, probMeasureOfCDF_Iio]

end CaratheodoryCDF

section ParetoAndNormal

/-- Standard `Pareto(1)` CDF: `0` for `x ≤ 1`, `1 - 1 / x` for `x > 1`. -/
noncomputable def paretoCDF (x : ℝ) : ℝ :=
  if x ≤ 1 then 0 else 1 - 1 / x

lemma paretoCDF_eq_max (x : ℝ) : paretoCDF x = 1 - 1 / max 1 x := by
  unfold paretoCDF
  by_cases hx : x ≤ 1
  · rw [ite_eq_left hx, max_eq_left hx]; norm_num
  · rw [ite_eq_right hx, max_eq_right (le_of_not_ge hx)]

lemma paretoCDF_mono : Monotone paretoCDF := by
  intro x y hxy
  rw [paretoCDF_eq_max, paretoCDF_eq_max]
  have h1 : (0 : ℝ) < max 1 x := lt_of_lt_of_le one_pos (le_max_left 1 x)
  have h2 : max 1 x ≤ max 1 y := max_le_max_left 1 hxy
  linarith [one_div_le_one_div_of_le h1 h2]

lemma paretoCDF_continuous : Continuous paretoCDF := by
  have heq : paretoCDF = fun x => 1 - 1 / max 1 x := funext paretoCDF_eq_max
  rw [heq]
  refine continuous_const.sub (continuous_const.div (continuous_const.max continuous_id) fun x =>
    ?_)
  exact (lt_of_lt_of_le one_pos (le_max_left 1 x)).ne'

lemma paretoCDF_tendsto_atBot : Tendsto paretoCDF atBot (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_le_atBot (1 : ℝ)] with x hx
  simp [paretoCDF, hx]

lemma paretoCDF_tendsto_atTop : Tendsto paretoCDF atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ => 1 - 1 / x) atTop (𝓝 1) := by
    simpa [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  simp [paretoCDF, not_le.mpr hx]

/-- Exact standard `Pareto(1)` probability measure on `ℝ`. -/
noncomputable def pareto1 : SubProbMeasure ℝ :=
  probMeasureOfCDF paretoCDF paretoCDF_mono paretoCDF_continuous
    paretoCDF_tendsto_atBot paretoCDF_tendsto_atTop

lemma pareto1_univ : pareto1.prob Set.univ = 1 :=
  probMeasureOfCDF_univ _ _ _ _

lemma pareto1_Iic (x : ℝ) : pareto1.prob (Set.Iic x) = paretoCDF x :=
  probMeasureOfCDF_Iic _ _ _ _ x

lemma pareto1_Ioi (x : ℝ) : pareto1.prob (Set.Ioi x) = 1 / max 1 x := by
  rw [pareto1, probMeasureOfCDF_Ioi, paretoCDF_eq_max]; ring

lemma pareto1_Ioi_of_ge_one {x : ℝ} (hx : 1 ≤ x) : pareto1.prob (Set.Ioi x) = 1 / x := by
  rw [pareto1_Ioi, max_eq_right hx]

lemma pareto1_Ioi_of_le_one {x : ℝ} (hx : x ≤ 1) : pareto1.prob (Set.Ioi x) = 1 := by
  rw [pareto1_Ioi, max_eq_left hx, div_one]

lemma pareto1_Ici_of_ge_one {x : ℝ} (hx : 1 ≤ x) : pareto1.prob (Set.Ici x) = 1 / x := by
  rw [pareto1, probMeasureOfCDF_Ici, paretoCDF_eq_max, max_eq_right hx]; ring

/-- Exact standard normal `N(0, 1)` probability measure on `ℝ`. -/
noncomputable def stdNormal : SubProbMeasure ℝ :=
  probMeasureOfCDF normalCDF normalCDF_strictMono.monotone normalCDF_continuous
    normalCDF_tendsto_atBot normalCDF_tendsto_atTop

lemma stdNormal_univ : stdNormal.prob Set.univ = 1 :=
  probMeasureOfCDF_univ _ _ _ _

lemma stdNormal_Iic (x : ℝ) : stdNormal.prob (Set.Iic x) = normalCDF x :=
  probMeasureOfCDF_Iic _ _ _ _ x

lemma stdNormal_Ioi (x : ℝ) : stdNormal.prob (Set.Ioi x) = 1 - normalCDF x :=
  probMeasureOfCDF_Ioi _ _ _ _ x

lemma stdNormal_Ioc {a b : ℝ} (hab : a ≤ b) :
    stdNormal.prob (Set.Ioc a b) = normalCDF b - normalCDF a :=
  probMeasureOfCDF_Ioc _ _ _ _ hab

lemma stdNormal_Ioo {a b : ℝ} (hab : a ≤ b) :
    stdNormal.prob (Set.Ioo a b) = normalCDF b - normalCDF a :=
  probMeasureOfCDF_Ioo _ _ _ _ hab

lemma stdNormal_singleton (x : ℝ) : stdNormal.prob {x} = 0 :=
  probMeasureOfCDF_singleton _ _ _ _ x

/-- Reflection invariance of `stdNormal`: `-Z ~ Z`. -/
lemma stdNormal_neg :
    SubProbEq (stdNormal.map (fun x : ℝ => -x) (measurable_of_continuous_real continuous_neg))
      stdNormal := by
  refine SubProbMeasure.ext_of_Iic ?_ fun c => ?_
  · exact stdNormal_univ.trans stdNormal_univ.symm
  · change stdNormal.prob ((fun x : ℝ => -x) ⁻¹' Set.Iic c) = stdNormal.prob (Set.Iic c)
    have hpre : (fun x : ℝ => -x) ⁻¹' Set.Iic c = Set.Ici (-c) := by
      ext x; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ici];
        constructor <;> intro h <;> linarith
    rw [hpre, stdNormal, probMeasureOfCDF_Ici, probMeasureOfCDF_Iic, normalCDF_neg]
    ring

/-- Standard i.i.d. `N`-dimensional Gaussian probability measure `N(0, I_N)` on `Fin N → ℝ`. -/
noncomputable def stdNormalPi (N : ℕ) : SubProbMeasure (Fin N → ℝ) :=
  iidSubProb stdNormal N

lemma stdNormalPi_univ (N : ℕ) : (stdNormalPi N).prob Set.univ = 1 := by
  rw [stdNormalPi, iidSubProb_univ, stdNormal_univ, one_pow]

end ParetoAndNormal

section OrthogonalInvariance

/-! #### Exact Riemann Integral Representation & `O(N)` Rotational Invariance of `stdNormalPi` -/

lemma riemannInt_eq_zero_of_eq_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h0 : ∀ x ∈ Set.Icc a b, f x = 0) :
    riemannInt f a b = 0 := by
  rw [riemannInt_congr hab h0, riemannInt_const, zero_mul]

lemma riemannInt_extend_zero {f : ℝ → ℝ} {a b A B : ℝ} (hAa : A ≤ a) (hab : a ≤ b) (hBb : b ≤ B)
    (hf : Continuous f) (h0 : ∀ x : ℝ, x < a ∨ b < x → f x = 0) :
    riemannInt f A B = riemannInt f a b := by
  have h1 : riemannInt f A a = 0 := by
    refine riemannInt_eq_zero_of_eq_zero hAa fun x hx => ?_
    by_cases hxa : x = a
    · rw [hxa]
      have hseq : Tendsto (fun n : ℕ => a - 1 / ((n : ℝ) + 1)) atTop (𝓝 a) := by
        simpa using (tendsto_const_nhds (x := a)).sub tendsto_one_div_add_atTop_nhds_zero_nat
      have hflim : Tendsto (fun n : ℕ => f (a - 1 / ((n : ℝ) + 1))) atTop (𝓝 (f a)) :=
        hf.continuousAt.tendsto.comp hseq
      have hzero : Tendsto (fun n : ℕ => f (a - 1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        refine tendsto_const_nhds.congr fun n => (h0 _ (Or.inl ?_)).symm
        linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
      exact tendsto_nhds_unique hflim hzero
    · exact h0 x (Or.inl (lt_of_le_of_ne hx.2 hxa))
  have h2 : riemannInt f b B = 0 := by
    refine riemannInt_eq_zero_of_eq_zero hBb fun x hx => ?_
    by_cases hxb : x = b
    · rw [hxb]
      have hseq : Tendsto (fun n : ℕ => b + 1 / ((n : ℝ) + 1)) atTop (𝓝 b) := by
        simpa using (tendsto_const_nhds (x := b)).add tendsto_one_div_add_atTop_nhds_zero_nat
      have hflim : Tendsto (fun n : ℕ => f (b + 1 / ((n : ℝ) + 1))) atTop (𝓝 (f b)) :=
        hf.continuousAt.tendsto.comp hseq
      have hzero : Tendsto (fun n : ℕ => f (b + 1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        refine tendsto_const_nhds.congr fun n => (h0 _ (Or.inr ?_)).symm
        linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
      exact tendsto_nhds_unique hflim hzero
    · exact h0 x (Or.inr (lt_of_le_of_ne hx.1 (Ne.symm hxb)))
  rw [← riemannInt_split hAa (le_trans hab hBb) hf.continuousOn,
    ← riemannInt_split hab hBb hf.continuousOn, h1, h2, zero_add, add_zero]

/-- Exact Riemann integral formula for `stdNormal.expect g` on compactly supported continuous
`[0, 1]`-valued `g : ℝ → ℝ`. -/
lemma stdNormal_expect_continuous {g : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hg_cont : Continuous g) (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1)
    (hsupp : ∀ x, R ≤ |x| → g x = 0) :
    stdNormal.expect g = riemannInt (fun x => g x * gaussWeight x / gaussZ) (-R) R := by
  have hg_meas : Measurable g := measurable_of_continuous_real hg_cont
  have hR_le : -R ≤ R := by linarith
  have h2R_pos : 0 < 2 * R := by linarith
  have hfg_cont : Continuous (fun x => g x * gaussWeight x / gaussZ) :=
    (hg_cont.mul gaussWeight_continuous).div_const gaussZ
  have hg_uc : UniformContinuousOn g (Set.Icc (-R) R) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg_cont.continuousOn
  have hw_uc : UniformContinuousOn (fun x => gaussWeight x / gaussZ) (Set.Icc (-R) R) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      (gaussWeight_continuous.div_const gaussZ).continuousOn
  -- Show |stdNormal.expect g - riemannInt ...| ≤ ε for every ε > 0!
  refine eq_of_forall_dist_le fun ε hε => ?_
  rw [Real.dist_eq]
  obtain ⟨δ₁, hδ₁, huc₁⟩ := Metric.uniformContinuousOn_iff.mp hg_uc (ε / 3) (by linarith)
  obtain ⟨δ₂, hδ₂, huc₂⟩ := Metric.uniformContinuousOn_iff.mp hw_uc (ε / (6 * R)) (by positivity)
  have hriem := unifSum_tendsto hR_le hfg_cont.continuousOn
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hriem (ε / 3) (by linarith)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 * R / min δ₁ δ₂)
  let N := max (max N₁ N₂) 1
  have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hN_ge1 : N₁ ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
  have hN_ge2 : N₂ ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
  have hmesh_lt : 2 * R / (N : ℝ) < min δ₁ δ₂ := by
    have hmin_pos : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
    have hN_gt : 2 * R / min δ₁ δ₂ < (N : ℝ) := lt_of_lt_of_le hN₂ (by exact_mod_cast hN_ge2)
    rw [div_lt_iff₀ hNr]
    have := (div_lt_iff₀ hmin_pos).mp hN_gt
    linarith
  have hmesh_δ₁ : 2 * R / (N : ℝ) < δ₁ := lt_of_lt_of_le hmesh_lt (min_le_left _ _)
  have hmesh_δ₂ : 2 * R / (N : ℝ) < δ₂ := lt_of_lt_of_le hmesh_lt (min_le_right _ _)
  -- Partition [-R, R] into N subintervals I_k = Ioc (x_k) (x_{k+1})
  let xpt : ℕ → ℝ := fun k => -R + (k : ℝ) * (2 * R) / (N : ℝ)
  have hxpt_step : ∀ k : ℕ, xpt (k + 1) - xpt k = 2 * R / (N : ℝ) := fun k => by
    simp only [xpt]; push_cast; ring
  have hxpt_mono : ∀ k : ℕ, xpt k ≤ xpt (k + 1) := fun k => by
    linarith [hxpt_step k, div_pos h2R_pos hNr]
  have hxpt_0 : xpt 0 = -R := by simp [xpt]
  have hxpt_N : xpt N = R := by simp only [xpt]; field_simp [hNr.ne']; ring
  have hxpt_mem : ∀ k ≤ N, xpt k ∈ Set.Icc (-R) R := fun k hk => by
    have hk' : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
    simp only [xpt, Set.mem_Icc]
    constructor
    · linarith [div_nonneg (mul_nonneg (Nat.cast_nonneg k) h2R_pos.le) hNr.le]
    · have h1 : (k : ℝ) * (2 * R) / (N : ℝ) ≤ 2 * R := by
        rw [div_le_iff₀ hNr]; exact mul_le_mul_of_nonneg_right hk' h2R_pos.le |> fun h =>
          by linarith
      linarith
  -- Step function s(x) = ∑_{k < N} if x ∈ Ioc (xpt k) (xpt (k+1)) then g (xpt (k+1)) else 0
  classical
  let s : ℝ → ℝ := fun x =>
    ∑ k ∈ Finset.range N, if x ∈ Set.Ioc (xpt k) (xpt (k + 1)) then g (xpt (k + 1)) else 0
  have hs_meas : Measurable s :=
    measurable_finset_sum_real _ fun k _ =>
      measurable_ite_real (measurableSet_Ioc_real _ _) measurable_const measurable_const
  have hIoc_disj : ∀ k₁ k₂ : ℕ, k₁ ≠ k₂ →
      Disjoint (Set.Ioc (xpt k₁) (xpt (k₁ + 1))) (Set.Ioc (xpt k₂) (xpt (k₂ + 1))) := by
    intro k₁ k₂ hne
    wlog hlt : k₁ < k₂ generalizing k₁ k₂
    · exact (this k₂ k₁ hne.symm (by omega)).symm
    rw [Set.disjoint_left]
    intro x h1 h2
    have hle : xpt (k₁ + 1) ≤ xpt k₂ := by
      simp only [xpt]
      have hcast : ((k₁ + 1 : ℕ) : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast (by omega : k₁ + 1 ≤ k₂)
      have hmul : ((k₁ + 1 : ℕ) : ℝ) * (2 * R) / (N : ℝ) ≤ (k₂ : ℝ) * (2 * R) / (N : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcast h2R_pos.le) hNr.le
      linarith
    linarith [h1.2, h2.1]
  have hs_range : ∀ x : ℝ, 0 ≤ s x ∧ s x ≤ 1 := fun x => by
    constructor
    · exact Finset.sum_nonneg fun k _ => by split_ifs <;> [exact hg0 _; exact le_rfl]
    · by_cases hex : ∃ k ∈ Finset.range N, x ∈ Set.Ioc (xpt k) (xpt (k + 1))
      · obtain ⟨k, hk, hxk⟩ := hex
        have hsingle : s x = g (xpt (k + 1)) := by
          simp only [s]
          rw [Finset.sum_eq_single k]
          · simp [hxk]
          · intro j _ hjk
            have hnot : x ∉ Set.Ioc (xpt j) (xpt (j + 1)) :=
              Set.disjoint_left.mp (hIoc_disj k j hjk.symm) hxk
            simp [hnot]
          · intro hk'; exact (hk' hk).elim
        rw [hsingle]; exact hg1 _
      · push Not at hex
        have h0 : s x = 0 := Finset.sum_eq_zero fun k hk => by simp [hex k hk]
        rw [h0]; exact zero_le_one
  -- Pointwise bound |g x - s x| ≤ ε / 3 everywhere on ℝ!
  have hgs_diff : ∀ x : ℝ, |g x - s x| ≤ ε / 3 := by
    intro x
    by_cases hx : x ∈ Set.Ioc (-R) R
    · -- Find unique k < N with x ∈ Ioc (xpt k) (xpt (k+1))
      have hex : ∃ k ∈ Finset.range N, x ∈ Set.Ioc (xpt k) (xpt (k + 1)) := by
        let K := Nat.ceil ((x + R) * (N : ℝ) / (2 * R)) - 1
        have hxR_pos : 0 < x + R := by linarith [hx.1]
        have harg_pos : 0 < (x + R) * (N : ℝ) / (2 * R) := by positivity
        have hceil_pos : 1 ≤ Nat.ceil ((x + R) * (N : ℝ) / (2 * R)) :=
          Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr harg_pos).ne'
        have harg_le : (x + R) * (N : ℝ) / (2 * R) ≤ (N : ℝ) := by
          rw [div_le_iff₀ h2R_pos]
          have : x + R ≤ 2 * R := by linarith [hx.2]
          have := mul_le_mul_of_nonneg_right this hNr.le
          linarith
        have hceil_le : Nat.ceil ((x + R) * (N : ℝ) / (2 * R)) ≤ N := Nat.ceil_le.mpr harg_le
        refine ⟨K, Finset.mem_range.mpr (by omega), ?_, ?_⟩
        · have hlt : K < Nat.ceil ((x + R) * (N : ℝ) / (2 * R)) := by omega
          have hlt' : (K : ℝ) < (x + R) * (N : ℝ) / (2 * R) := Nat.lt_ceil.mp hlt
          simp only [xpt]
          have h1 : (K : ℝ) * (2 * R) < (x + R) * (N : ℝ) := (lt_div_iff₀ h2R_pos).mp hlt'
          have h2 : (K : ℝ) * (2 * R) / (N : ℝ) < x + R := (div_lt_iff₀ hNr).mpr h1
          linarith
        · have hK1 : ((K + 1 : ℕ) : ℝ) = (Nat.ceil ((x + R) * (N : ℝ) / (2 * R)) : ℝ) := by
            have : K + 1 = Nat.ceil ((x + R) * (N : ℝ) / (2 * R)) := by omega
            exact_mod_cast this
          have hge : (x + R) * (N : ℝ) / (2 * R) ≤ ((K + 1 : ℕ) : ℝ) := by
            rw [hK1]; exact Nat.le_ceil _
          simp only [xpt]
          have h1 : (x + R) * (N : ℝ) ≤ ((K + 1 : ℕ) : ℝ) * (2 * R) := (div_le_iff₀ h2R_pos).mp hge
          have h2 : x + R ≤ ((K + 1 : ℕ) : ℝ) * (2 * R) / (N : ℝ) := (le_div_iff₀ hNr).mpr h1
          linarith
      obtain ⟨k, hk, hxk⟩ := hex
      have hsingle : s x = g (xpt (k + 1)) := by
        simp only [s]
        rw [Finset.sum_eq_single k]
        · simp [hxk]
        · intro j _ hjk
          have hnot : x ∉ Set.Ioc (xpt j) (xpt (j + 1)) :=
            Set.disjoint_left.mp (hIoc_disj k j hjk.symm) hxk
          simp [hnot]
        · intro hk'; exact (hk' hk).elim
      rw [hsingle]
      have hk_lt : k < N := Finset.mem_range.mp hk
      have hdist : dist x (xpt (k + 1)) < δ₁ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxk.2)]
        have : xpt (k + 1) - x < xpt (k + 1) - xpt k := by linarith [hxk.1]
        linarith [hxpt_step k]
      exact le_of_lt (by
        simpa [Real.dist_eq] using huc₁ x ⟨hx.1.le,
        hx.2⟩ (xpt (k + 1)) (hxpt_mem (k + 1) hk_lt) hdist)
    · -- Outside Ioc (-R) R, both g x = 0 and s x = 0!
      have hg0x : g x = 0 := by
        apply hsupp
        simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
        rcases hx with hle | hgt
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have hs0x : s x = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk_lt : k < N := Finset.mem_range.mp hk
        have hnot : x ∉ Set.Ioc (xpt k) (xpt (k + 1)) := fun hxk => hx ⟨by
          have := (hxpt_mem k hk_lt.le).1; linarith [hxk.1],
          le_trans hxk.2 (hxpt_mem (k + 1) hk_lt).2⟩
        simp [hnot]
      rw [hg0x, hs0x, sub_zero, abs_zero]
      linarith
  -- Step 1: |stdNormal.expect g - stdNormal.expect s| ≤ ε / 3
  have hpart1 : |stdNormal.expect g - stdNormal.expect s| ≤ ε / 3 := by
    rw [abs_le]; constructor
    · have hle := stdNormal.expect_add_const_le hs_meas hg_meas (by linarith : 0 ≤ ε / 3)
        (fun x => by linarith [(abs_le.mp (hgs_diff x)).1]) (fun x => (hs_range x).1) hg0 hg1
      rw [stdNormal_univ, mul_one] at hle; linarith
    · have hle := stdNormal.expect_add_const_le hg_meas hs_meas (by linarith : 0 ≤ ε / 3)
        (fun x => by linarith [(abs_le.mp (hgs_diff x)).2]) hg0 (fun x => (hs_range x).1) (fun x =>
          (hs_range x).2)
      rw [stdNormal_univ, mul_one] at hle; linarith
  -- Compute stdNormal.expect s explicitly!
  have hs_exp : stdNormal.expect s = ∑ k ∈ Finset.range N,
      g (xpt (k + 1)) * (riemannInt gaussWeight (xpt k) (xpt (k + 1)) / gaussZ) := by
    have hsum := stdNormal.expect_finset_sum_fun (Finset.range N)
      (f := fun k x => if x ∈ Set.Ioc (xpt k) (xpt (k + 1)) then g (xpt (k + 1)) else 0)
      (fun k _ =>
        measurable_ite_real (measurableSet_Ioc_real _ _) measurable_const measurable_const)
      (fun k _ x => by split_ifs <;> [exact hg0 _; exact le_rfl])
      (fun x => (hs_range x).2)
    rw [show s = fun x =>
      ∑ k ∈ Finset.range N,
      if x ∈ Set.Ioc (xpt k) (xpt (k + 1)) then g (xpt (k + 1)) else 0 from rfl, hsum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have heq_f : (fun x => if x ∈ Set.Ioc (xpt k) (xpt (k + 1)) then g (xpt (k + 1)) else 0) =
        fun x => g (xpt (k + 1)) * (if x ∈ Set.Ioc (xpt k) (xpt (k + 1)) then (1 : ℝ) else 0) := by
      ext x; split_ifs <;> ring
    rw [heq_f, stdNormal.expect_const_mul_fun (hg0 _) (hg1 _)
        (measurable_ite_real (measurableSet_Ioc_real _ _) measurable_const measurable_const)
        (fun x => by split_ifs <;> norm_num) (fun x => by split_ifs <;> norm_num),
      stdNormal.expect_indicator, stdNormal_Ioc (hxpt_mono k), normalCDF_sub (hxpt_mono k)]
  -- Step 2: compare stdNormal.expect s with right-endpoint Riemann sum = unifSum!
  have hright_eq_left : (2 * R / (N : ℝ)) * ∑ k ∈ Finset.range N,
      (g (xpt (k + 1)) * gaussWeight (xpt (k + 1)) / gaussZ) =
      unifSum (fun x => g x * gaussWeight x / gaussZ) (-R) R N := by
    unfold unifSum
    have h2R : R - -R = 2 * R := by ring
    rw [h2R]
    congr 1
    -- Shift sum index: f(xpt N) = f(R) = 0 and f(xpt 0) = f(-R) = 0!
    have htele := Finset.sum_range_sub (fun k => g (xpt k) * gaussWeight (xpt k) / gaussZ) N
    have h0 : g (xpt 0) = 0 := by rw [hxpt_0]; exact hsupp (-R) (by rw [abs_neg, abs_of_pos hR])
    have hN0 : g (xpt N) = 0 := by rw [hxpt_N]; exact hsupp R (by rw [abs_of_pos hR])
    rw [hN0, h0] at htele
    simp only [zero_mul, zero_div, sub_self] at htele
    have hsub := Finset.sum_sub_distrib (s := Finset.range N)
      (f := fun k => g (xpt (k + 1)) * gaussWeight (xpt (k + 1)) / gaussZ)
      (g := fun k => g (xpt k) * gaussWeight (xpt k) / gaussZ)
    rw [hsub] at htele
    have heq_sum : ∑ k ∈ Finset.range N, g (xpt (k + 1)) * gaussWeight (xpt (k + 1)) / gaussZ =
        ∑ k ∈ Finset.range N, g (xpt k) * gaussWeight (xpt k) / gaussZ := sub_eq_zero.mp htele
    rw [heq_sum]
  have hpart2 : |stdNormal.expect s - unifSum (fun x => g x * gaussWeight x / gaussZ) (-R) R N| ≤
    ε / 3 := by
    rw [hs_exp, ← hright_eq_left, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc |∑ k ∈ Finset.range N,
      (g (xpt (k + 1)) * (riemannInt gaussWeight (xpt k) (xpt (k + 1)) / gaussZ) -
            2 * R / (N : ℝ) * (g (xpt (k + 1)) * gaussWeight (xpt (k + 1)) / gaussZ))|
        ≤ ∑ k ∈ Finset.range N,
          |g (xpt (k + 1)) * (riemannInt gaussWeight (xpt k) (xpt (k + 1)) / gaussZ) -
            2 * R / (N : ℝ) * (g (xpt (k + 1)) * gaussWeight (xpt (k + 1)) / gaussZ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range N, (ε / (3 * (N : ℝ))) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk_lt : k < N := Finset.mem_range.mp hk
          have hfac : g (xpt (k + 1)) * (riemannInt gaussWeight (xpt k) (xpt (k + 1)) / gaussZ) -
              2 * R / (N : ℝ) * (g (xpt (k + 1)) * gaussWeight (xpt (k + 1)) / gaussZ) =
              g (xpt (k + 1)) *
                (riemannInt (fun t => gaussWeight t / gaussZ - gaussWeight (xpt (k + 1)) / gaussZ)
                (xpt k) (xpt (k + 1))) := by
            have h1 : riemannInt (fun t => gaussWeight t / gaussZ) (xpt k) (xpt (k + 1)) =
                riemannInt gaussWeight (xpt k) (xpt (k + 1)) / gaussZ := by
              have hc :=
                riemannInt_const_mul (gaussZ⁻¹) (hxpt_mono k) gaussWeight_continuous.continuousOn
              simpa [div_eq_inv_mul] using hc
            rw [riemannInt_sub (hxpt_mono k) (gaussWeight_continuous.div_const gaussZ).continuousOn
              continuousOn_const,
              h1, riemannInt_const, hxpt_step k]
            ring
          rw [hfac, abs_mul, abs_of_nonneg (hg0 _)]
          have hint_le :
            |riemannInt (fun t => gaussWeight t / gaussZ - gaussWeight (xpt (k + 1)) / gaussZ)
              (xpt k) (xpt (k + 1))| ≤ (ε / (6 * R)) * (2 * R / (N : ℝ)) := by
            calc |riemannInt _ (xpt k) (xpt (k + 1))|
                ≤ riemannInt (fun t =>
                  |gaussWeight t / gaussZ - gaussWeight (xpt (k + 1)) / gaussZ|)
                    (xpt k) (xpt (k + 1)) :=
                  riemannInt_abs_le (hxpt_mono k)
                    ((gaussWeight_continuous.div_const gaussZ).sub continuous_const).continuousOn
              _ ≤ riemannInt (fun _ => ε / (6 * R)) (xpt k) (xpt (k + 1)) := by
                  refine riemannInt_mono (hxpt_mono k)
                    (continuous_abs.comp
                      ((gaussWeight_continuous.div_const gaussZ).sub continuous_const)).continuousOn
                    continuousOn_const fun t ht => le_of_lt ?_
                  have htm : t ∈ Set.Icc (-R) R :=
                    ⟨le_trans (hxpt_mem k hk_lt.le).1 ht.1,
                      le_trans ht.2 (hxpt_mem (k + 1) hk_lt).2⟩
                  have hd : dist t (xpt (k + 1)) < δ₂ := by
                    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)]
                    linarith [ht.1, hxpt_step k]
                  simpa [Real.dist_eq] using huc₂ t htm (xpt (k + 1)) (hxpt_mem (k + 1) hk_lt) hd
              _ = (ε / (6 * R)) * (2 * R / (N : ℝ)) := by rw [riemannInt_const, hxpt_step k]
          have hcalc : (ε / (6 * R)) * (2 * R / (N : ℝ)) = ε / (3 * (N : ℝ)) := by
            field_simp [hR.ne', hNr.ne']; ring
          calc g (xpt (k + 1)) * |riemannInt _ (xpt k) (xpt (k + 1))|
              ≤ 1 * ((ε / (6 * R)) * (2 * R / (N : ℝ))) :=
                mul_le_mul (hg1 _) hint_le (abs_nonneg _) zero_le_one
            _ = ε / (3 * (N : ℝ)) := by rw [one_mul, hcalc]
      _ = ε / 3 := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp [hNr.ne']
  -- Step 3: |unifSum ... - riemannInt ...| < ε / 3
  have hpart3 : |unifSum (fun x => g x * gaussWeight x / gaussZ) (-R) R N -
      riemannInt (fun x => g x * gaussWeight x / gaussZ) (-R) R| ≤ ε / 3 :=
    le_of_lt (by simpa [Real.dist_eq] using hN₁ N hN_ge1)
  have htri : |stdNormal.expect g - riemannInt (fun x => g x * gaussWeight x / gaussZ) (-R) R| ≤
      |stdNormal.expect g - stdNormal.expect s| +
      |stdNormal.expect s - unifSum (fun x => g x * gaussWeight x / gaussZ) (-R) R N| +
      |unifSum (fun x => g x * gaussWeight x / gaussZ) (-R) R N -
        riemannInt (fun x => g x * gaussWeight x / gaussZ) (-R) R| := by
    have h1 : stdNormal.expect g - riemannInt (fun x => g x * gaussWeight x / gaussZ) (-R) R =
        (stdNormal.expect g - stdNormal.expect s) +
        ((stdNormal.expect s - unifSum (fun x => g x * gaussWeight x / gaussZ) (-R) R N) +
         (unifSum (fun x => g x * gaussWeight x / gaussZ) (-R) R N -
           riemannInt (fun x => g x * gaussWeight x / gaussZ) (-R) R)) := by ring
    rw [h1]
    have ha := abs_add_le (stdNormal.expect g - stdNormal.expect s)
      ((stdNormal.expect s - unifSum (fun x => g x * gaussWeight x / gaussZ) (-R) R N) +
       (unifSum (fun x => g x * gaussWeight x / gaussZ) (-R) R N -
         riemannInt (fun x => g x * gaussWeight x / gaussZ) (-R) R))
    have hb :=
      abs_add_le (stdNormal.expect s - unifSum (fun x => g x * gaussWeight x / gaussZ) (-R) R N)
      (unifSum (fun x => g x * gaussWeight x / gaussZ) (-R) R N -
        riemannInt (fun x => g x * gaussWeight x / gaussZ) (-R) R)
    linarith
  linarith

/-- Exact 2D Riemann integral formula for `(stdNormal.prod stdNormal).expect h` on compactly
supported continuous `[0, 1]`-valued `h : ℝ × ℝ → ℝ`. -/
lemma stdNormal_prod_expect_continuous {h : ℝ × ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hh_cont : Continuous h) (hh0 : ∀ p, 0 ≤ h p) (hh1 : ∀ p, h p ≤ 1)
    (hsupp : ∀ p : ℝ × ℝ, R ≤ |p.1| ∨ R ≤ |p.2| → h p = 0) :
    (stdNormal.prod stdNormal).expect h =
      riemannInt (fun x =>
        riemannInt (fun y =>
        h (x, y) * gaussWeight x * gaussWeight y / (gaussZ * gaussZ)) (-R) R) (-R) R := by
  have hh_meas : Measurable h := measurable_of_continuous_prod_real hh_cont
  rw [expect_prod stdNormal stdNormal hh_meas]
  let G : ℝ → ℝ := fun x => stdNormal.expect (fun y => h (x, y))
  have hG_eq : ∀ x : ℝ, G x = riemannInt (fun y => h (x, y) * gaussWeight y / gaussZ) (-R) R :=
    fun x =>
    stdNormal_expect_continuous hR (hh_cont.comp (continuous_const.prodMk continuous_id))
      (fun y => hh0 (x, y)) (fun y => hh1 (x, y)) (fun y hy => hsupp (x, y) (Or.inr hy))
  have hG_cont : Continuous G := by
    rw [continuous_iff_continuousAt]
    intro x₀
    let M := |x₀| + 1
    have hcontOn : ContinuousOn (fun p : ℝ × ℝ => h p * gaussWeight p.2 / gaussZ)
        (Set.Icc (-M) M ×ˢ Set.Icc (-R) R) :=
      ((hh_cont.mul (gaussWeight_continuous.comp continuous_snd)).div_const gaussZ).continuousOn
    have hc := continuousOn_riemannInt_param (by linarith : -R ≤ R) hcontOn
    have hG_eq' : G = fun x => riemannInt (fun y => h (x, y) * gaussWeight y / gaussZ) (-R) R :=
      funext hG_eq
    rw [hG_eq']
    refine hc.continuousAt (Icc_mem_nhds ?_ ?_)
    · simp only [M]; linarith [neg_abs_le x₀]
    · simp only [M]; linarith [le_abs_self x₀]
  have hG0 : ∀ x, 0 ≤ G x := fun x =>
    stdNormal.expect_nonneg
      (measurable_of_continuous_real (hh_cont.comp (continuous_const.prodMk continuous_id)))
  have hG1 : ∀ x, G x ≤ 1 := fun x =>
    le_trans
      (stdNormal.expect_le_univ
      (measurable_of_continuous_real (hh_cont.comp (continuous_const.prodMk continuous_id))))
      stdNormal_univ.le
  have hG_supp : ∀ x, R ≤ |x| → G x = 0 := fun x hx => by
    rw [hG_eq x]
    refine riemannInt_eq_zero_of_eq_zero (by linarith) fun y _ => ?_
    rw [hsupp (x, y) (Or.inl hx), zero_mul, zero_div]
  change stdNormal.expect G = _
  rw [stdNormal_expect_continuous hR hG_cont hG0 hG1 hG_supp]
  refine riemannInt_congr (by linarith) fun x _ => ?_
  rw [hG_eq x]
  have hinner_cont : ContinuousOn (fun y => h (x, y) * gaussWeight y / gaussZ) (Set.Icc (-R) R) :=
    (((hh_cont.comp (continuous_const.prodMk continuous_id)).mul gaussWeight_continuous).div_const
      gaussZ).continuousOn
  have hcm := riemannInt_const_mul (gaussWeight x / gaussZ) (by linarith : -R ≤ R) hinner_cont
  have hmul_comm : riemannInt (fun y => h (x, y) * gaussWeight y / gaussZ) (-R) R *
    gaussWeight x / gaussZ =
      (gaussWeight x / gaussZ) * riemannInt (fun y => h (x, y) * gaussWeight y / gaussZ) (-R) R :=
        by ring
  rw [hmul_comm, ← hcm]
  refine riemannInt_congr (by linarith) fun y _ => by ring

/-- 2D Riemann integral invariance under vertical shear `(x, y) ↦ (x, y + a * x)`. -/
lemma riemannInt_2d_shear_y {F : ℝ × ℝ → ℝ} (a : ℝ) {K M : ℝ}
    (hK : 0 < K) (hM : K + |a| * K ≤ M) (hF : Continuous F)
    (hsupp : ∀ p : ℝ × ℝ, K ≤ |p.1| ∨ K ≤ |p.2| → F p = 0) :
    riemannInt (fun x => riemannInt (fun y => F (x, y + a * x)) (-M) M) (-M) M =
      riemannInt (fun x => riemannInt (fun y => F (x, y)) (-M) M) (-M) M := by
  have hKM : K ≤ M := by linarith [mul_nonneg (abs_nonneg a) hK.le]
  have hM0 : -M ≤ M := by linarith
  refine riemannInt_congr hM0 fun x _ => ?_
  by_cases hx : K ≤ |x|
  · have h1 : riemannInt (fun y => F (x, y + a * x)) (-M) M = 0 :=
      riemannInt_eq_zero_of_eq_zero hM0 fun y _ => hsupp (x, y + a * x) (Or.inl hx)
    have h2 : riemannInt (fun y => F (x, y)) (-M) M = 0 :=
      riemannInt_eq_zero_of_eq_zero hM0 fun y _ => hsupp (x, y) (Or.inl hx)
    rw [h1, h2]
  · push Not at hx
    have hax : |a * x| ≤ |a| * K := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx.le (abs_nonneg a)
    have h1 : -M + a * x ≤ -K := by linarith [(abs_le.mp hax).2]
    have h2 : K ≤ M + a * x := by linarith [(abs_le.mp hax).1]
    have hFx : Continuous (fun y => F (x, y)) := hF.comp (continuous_const.prodMk continuous_id)
    have hsupp_y : ∀ y : ℝ, y < -K ∨ K < y → F (x, y) = 0 := fun y hy =>
      hsupp (x, y) (Or.inr (by
        rcases hy with hlt | hgt
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith))
    have htr := riemannInt_translate (fun y => F (x, y)) (-M + a * x) (M + a * x) (-(a * x))
    have htr' : riemannInt (fun y => F (x, y + a * x)) (-M) M =
        riemannInt (fun y => F (x, y)) (-M + a * x) (M + a * x) := by
      simpa [sub_neg_eq_add, add_neg_cancel_right] using htr
    rw [htr',
      riemannInt_extend_zero h1 (by linarith : -K ≤ K) h2 hFx hsupp_y,
      ← riemannInt_extend_zero (by linarith : -M ≤ -K) (by linarith : -K ≤ K) hKM hFx hsupp_y]

/-- 2D Riemann integral invariance under horizontal shear `(x, y) ↦ (x + a * y, y)`. -/
lemma riemannInt_2d_shear_x {F : ℝ × ℝ → ℝ} (a : ℝ) {K M : ℝ}
    (hK : 0 < K) (hM : K + |a| * K ≤ M) (hF : Continuous F)
    (hsupp : ∀ p : ℝ × ℝ, K ≤ |p.1| ∨ K ≤ |p.2| → F p = 0) :
    riemannInt (fun x => riemannInt (fun y => F (x + a * y, y)) (-M) M) (-M) M =
      riemannInt (fun x => riemannInt (fun y => F (x, y)) (-M) M) (-M) M := by
  have hM0 : -M ≤ M := by linarith [mul_nonneg (abs_nonneg a) hK.le]
  have hF_sh : Continuous (fun p : ℝ × ℝ => F (p.1 + a * p.2, p.2)) :=
    hF.comp ((continuous_fst.add (continuous_const.mul continuous_snd)).prodMk continuous_snd)
  rw [riemannInt_fubini (F := fun p : ℝ × ℝ => F (p.1 + a * p.2, p.2)) hM0 hM0 hF_sh.continuousOn,
    riemannInt_fubini hM0 hM0 hF.continuousOn]
  exact riemannInt_2d_shear_y (F := fun p => F (p.2, p.1)) a hK hM
    (hF.comp continuous_swap) (fun p hp => hsupp (p.2, p.1) hp.symm)

/-- 2D Riemann integral invariance under area-preserving scaling `(x, y) ↦ (c * x, y / c)` (`c ≠
0`). -/
lemma riemannInt_2d_diag_scale {F : ℝ × ℝ → ℝ} {c : ℝ} (hc : c ≠ 0) {K M : ℝ}
    (hK : 0 < K) (hM1 : K / |c| ≤ M) (hM2 : |c| * K ≤ M) (hM3 : K ≤ M) (hF : Continuous F)
    (hsupp : ∀ p : ℝ × ℝ, K ≤ |p.1| ∨ K ≤ |p.2| → F p = 0) :
    riemannInt (fun x => riemannInt (fun y => F (c * x, y / c)) (-M) M) (-M) M =
      riemannInt (fun x => riemannInt (fun y => F (x, y)) (-M) M) (-M) M := by
  have hc_abs : 0 < |c| := abs_pos.mpr hc
  have hM0 : -M ≤ M := by linarith
  -- First handle positive scaling r > 0; negative c reduces via riemannInt_neg in both x and y!
  have hpos_case : ∀ (r : ℝ), 0 < r → K / r ≤ M → r * K ≤ M →
      ∀ (G : ℝ × ℝ → ℝ), Continuous G → (∀ p : ℝ × ℝ, K ≤ |p.1| ∨ K ≤ |p.2| → G p = 0) →
      riemannInt (fun x => riemannInt (fun y => G (r * x, y / r)) (-M) M) (-M) M =
        riemannInt (fun x => riemannInt (fun y => G (x, y)) (-M) M) (-M) M := by
    intro r hr hMr1 hMr2 G hG hGsupp
    have hinner : ∀ x : ℝ, riemannInt (fun y => G (r * x, y / r)) (-M) M =
        r * riemannInt (fun y => G (r * x, y)) (-M) M := fun x => by
      have hGx : Continuous (fun y => G (r * x, y)) :=
        hG.comp (continuous_const.prodMk continuous_id)
      have hsupp_y : ∀ y : ℝ, y < -K ∨ K < y → G (r * x, y) = 0 := fun y hy =>
        hGsupp (r * x, y) (Or.inr (by
          rcases hy with hlt | hgt
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith))
      have hsc := riemannInt_scale (fun y => G (r * x, y)) hr (a := -(M / r)) (b := M / r)
        (by linarith [div_pos (by linarith : 0 < M) hr]) hGx.continuousOn
      have h1 : r * -(M / r) = -M := by field_simp [hr.ne']
      have h2 : r * (M / r) = M := by field_simp [hr.ne']
      rw [h1, h2] at hsc
      rw [hsc]
      congr 1
      have hK_le : K ≤ M / r := by rw [le_div_iff₀ hr]; linarith
      rw [riemannInt_extend_zero (by linarith : -(M / r) ≤ -K) (by
        linarith : -K ≤ K) hK_le hGx hsupp_y,
        ← riemannInt_extend_zero (by linarith : -M ≤ -K) (by linarith : -K ≤ K) hM3 hGx hsupp_y]
    have houter_cont : Continuous (fun x => riemannInt (fun y => G (x, y)) (-M) M) := by
      rw [continuous_iff_continuousAt]
      intro x₀
      let B := |x₀| + 1
      have hc := continuousOn_riemannInt_param (a := -B) (b := B) hM0 hG.continuousOn
      exact hc.continuousAt
        (Icc_mem_nhds (by simp only [B]; linarith [neg_abs_le x₀]) (by
          simp only [B]; linarith [le_abs_self x₀]))
    have houter_supp : ∀ x : ℝ, x < -K ∨ K < x → riemannInt (fun y => G (x, y)) (-M) M = 0 :=
      fun x hx =>
      riemannInt_eq_zero_of_eq_zero hM0
        fun y _ =>
          hGsupp (x, y) (Or.inl (by
          rcases hx with hlt | hgt
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith))
    have hcongr : riemannInt (fun x => riemannInt (fun y => G (r * x, y / r)) (-M) M) (-M) M =
        r * riemannInt (fun x => riemannInt (fun y => G (r * x, y)) (-M) M) (-M) M := by
      rw [riemannInt_congr hM0 (fun x _ => hinner x),
        riemannInt_const_mul (f := fun x => riemannInt (fun y => G (r * x, y)) (-M) M) r hM0
          (houter_cont.comp (continuous_const.mul continuous_id)).continuousOn]
    rw [hcongr]
    have hinv : 0 < 1 / r := div_pos one_pos hr
    have hsc2 := riemannInt_scale (fun x => riemannInt (fun y => G (x, y)) (-M) M) hinv
      (a := -(r * M)) (b := r * M) (by
        linarith [mul_pos hr (by linarith : 0 < M)]) houter_cont.continuousOn
    have h3 : (1 / r) * -(r * M) = -M := by field_simp [hr.ne']
    have h4 : (1 / r) * (r * M) = M := by field_simp [hr.ne']
    have h5 : (fun x : ℝ => riemannInt (fun y => G (x / (1 / r), y)) (-M) M) =
        fun x : ℝ => riemannInt (fun y => G (r * x, y)) (-M) M := by
      ext x; congr 1; ext y; congr 1; rw [one_div, div_inv_eq_mul, mul_comm]
    rw [h3, h4, h5] at hsc2
    rw [hsc2]
    have hK_le2 : K ≤ r * M := by have := (div_le_iff₀ hr).mp hMr1; linarith
    rw [riemannInt_extend_zero (by linarith : -(r * M) ≤ -K) (by
      linarith : -K ≤ K) hK_le2 houter_cont houter_supp,
      ← riemannInt_extend_zero (by linarith : -M ≤ -K) (by
        linarith : -K ≤ K) hM3 houter_cont houter_supp]
    field_simp [hr.ne']
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · have hpos : 0 < -c := by linarith
    have habs : |c| = -c := abs_of_neg hc_neg
    rw [habs] at hM1 hM2
    let G : ℝ × ℝ → ℝ := fun p => F (-p.1, -p.2)
    have hG : Continuous G := hF.comp (continuous_fst.neg.prodMk continuous_snd.neg)
    have hGsupp : ∀ p : ℝ × ℝ, K ≤ |p.1| ∨ K ≤ |p.2| → G p = 0 := fun p hp =>
      hsupp (-p.1, -p.2) (by simpa [abs_neg] using hp)
    have h1 : (fun x => riemannInt (fun y => F (c * x, y / c)) (-M) M) =
        fun x => riemannInt (fun y => G ((-c) * x, y / (-c))) (-M) M := by
      ext x; congr 1; ext y; simp only [G]
      have hp : (c * x, y / c) = (-((-c) * x), -(y / (-c))) := Prod.ext (by ring) (by ring)
      rw [hp]
    rw [h1, hpos_case (-c) hpos hM1 hM2 G hG hGsupp]
    -- Now show ∬ G(x, y) = ∬ F(x, y) using riemannInt_neg twice!
    have hneg_y : ∀ x : ℝ, riemannInt (fun y => F (-x, -y)) (-M) M =
        riemannInt (fun y => F (-x, y)) (-M) M := fun x => by
      have := riemannInt_neg (f :=
        fun y => F (-x, y)) hM0 (hF.comp (continuous_const.prodMk continuous_id)).continuousOn
      simpa using this
    rw [riemannInt_congr hM0 (fun x _ => hneg_y x)]
    have := riemannInt_neg (f := fun x => riemannInt (fun y => F (x, y)) (-M) M) hM0
      (continuousOn_riemannInt_param hM0 hF.continuousOn)
    simpa using this
  · rw [abs_of_pos hc_pos] at hM1 hM2
    exact hpos_case c hc_pos hM1 hM2 F hF hsupp

/-- 2D planar rotation `(x, y) ↦ (c * x - s * y, s * x + c * y)`. -/
def rot2D (c s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (c * p.1 - s * p.2, s * p.1 + c * p.2)

lemma continuous_rot2D (c s : ℝ) : Continuous (rot2D c s) :=
  ((continuous_const.mul continuous_fst).sub (continuous_const.mul continuous_snd)).prodMk
    ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))

lemma measurable_rot2D (c s : ℝ) : Measurable (rot2D c s) :=
  (measurable_sub_real (measurable_const_mul_real c measurable_fst)
    (measurable_const_mul_real s measurable_snd)).prodMk
  (measurable_add_real (measurable_const_mul_real s measurable_fst)
    (measurable_const_mul_real c measurable_snd))


end OrthogonalInvariance
end MeasuresAndInvariance
end SolveAll.HuslerReissDomainGoodnessOfFit

end

end Papers.hr_gof
