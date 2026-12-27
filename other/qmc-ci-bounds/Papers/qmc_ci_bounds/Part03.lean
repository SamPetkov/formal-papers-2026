module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Impossibility of Finite-Sample Valid Randomized Quasi-Monte Carlo Confidence
Intervals from Replicate Means Without Integrand Bounds",
Hexagon 2612.01053v1 (30 November 2026), https://hexagonmath.org/2612.01053v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/qmc-ci-bounds-lean/tree/035607762c6c9f3eec9af3a4f07bebdf4cd79d29
-/

public import Papers.qmc_ci_bounds.Part02

/-!
# Impossibility of Finite-Sample Valid Randomized Quasi-Monte Carlo Confidence Intervals from
Replicate Means Without Integrand Bounds (Part 3)

Part 3 of 9 of the Lean 4 formalization of Hexagon `2612.01053v1`.
-/

namespace Papers.qmc_ci_bounds

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology Matrix
open Filter Set Function
namespace SolveAll.QMCConfidenceIntervalsNoEnvelope
section CantorProduct

lemma isCarath_union {α : Type*} {m : MeasureTheory.OuterMeasure α} {s₁ s₂ : Set α}
    (h1 : IsCarath m s₁) (h2 : IsCarath m s₂) : IsCarath m (s₁ ∪ s₂) := by
  intro t
  have hsplit : m (t ∩ (s₁ ∪ s₂)) ≤ m (t ∩ s₁) + m ((t \ s₁) ∩ s₂) := by
    have hsub : t ∩ (s₁ ∪ s₂) ⊆ (t ∩ s₁) ∪ ((t \ s₁) ∩ s₂) := by
      intro x ⟨hx, hx12⟩
      by_cases h : x ∈ s₁
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨⟨hx, h⟩, hx12.resolve_left h⟩
    exact (MeasureTheory.measure_mono hsub).trans (MeasureTheory.measure_union_le _ _)
  have hdiff : t \ (s₁ ∪ s₂) = (t \ s₁) \ s₂ := by ext x; simp [not_or, and_assoc]
  calc m (t ∩ (s₁ ∪ s₂)) + m (t \ (s₁ ∪ s₂))
      ≤ m (t ∩ s₁) + m ((t \ s₁) ∩ s₂) + m ((t \ s₁) \ s₂) := by
        rw [hdiff]; exact add_le_add_left hsplit _
    _ = m (t ∩ s₁) + (m ((t \ s₁) ∩ s₂) + m ((t \ s₁) \ s₂)) := add_assoc _ _ _
    _ ≤ m (t ∩ s₁) + m (t \ s₁) := add_le_add_right (h2 (t \ s₁)) _
    _ ≤ m t := h1 t

lemma isCarath_biUnion_finset {α : Type*} {m : MeasureTheory.OuterMeasure α}
    (f : ℕ → Set α) (hf : ∀ n, IsCarath m (f n)) (N : ℕ) :
    IsCarath m (⋃ k ∈ Finset.range N, f k) := by
  induction N with
  | zero => simpa using isCarath_empty m
  | succ N ih =>
    have heq : (⋃ k ∈ Finset.range (N + 1), f k) = (⋃ k ∈ Finset.range N, f k) ∪ f N := by
      ext x; simp [Finset.mem_range, le_iff_lt_or_eq, or_comm]
    rw [heq]; exact isCarath_union ih (hf N)

lemma isCarath_disjoint_sum {α : Type*} {m : MeasureTheory.OuterMeasure α}
    (f : ℕ → Set α) (hf : ∀ n, IsCarath m (f n)) (hd : Pairwise (Disjoint on f))
    (t : Set α) (N : ℕ) :
    m (t ∩ ⋃ k ∈ Finset.range N, f k) = ∑ k ∈ Finset.range N, m (t ∩ f k) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have heq : (⋃ k ∈ Finset.range (N + 1), f k) = (⋃ k ∈ Finset.range N, f k) ∪ f N := by
      ext x; simp [Finset.mem_range, le_iff_lt_or_eq, or_comm]
    have h1 := (isCarath_iff_eq.mp (hf N)) (t ∩ ((⋃ k ∈ Finset.range N, f k) ∪ f N))
    have ha : (t ∩ ((⋃ k ∈ Finset.range N, f k) ∪ f N)) ∩ f N = t ∩ f N := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_union]
      exact ⟨fun ⟨⟨ht, _⟩, hfn⟩ => ⟨ht, hfn⟩, fun ⟨ht, hfn⟩ => ⟨⟨ht, Or.inr hfn⟩, hfn⟩⟩
    have hb : (t ∩ ((⋃ k ∈ Finset.range N, f k) ∪ f N)) \ f N = t ∩ ⋃ k ∈ Finset.range N, f k := by
      ext x; simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union, Set.mem_iUnion,
        Finset.mem_range]
      constructor
      · rintro ⟨⟨ht, ⟨k, hk, hxk⟩ | hxn⟩, hnot⟩
        · exact ⟨ht, k, hk, hxk⟩
        · exact (hnot hxn).elim
      · rintro ⟨ht, k, hk, hxk⟩
        refine ⟨⟨ht, Or.inl ⟨k, hk, hxk⟩⟩, fun hxn => ?_⟩
        exact Set.disjoint_left.mp (hd (Nat.ne_of_lt hk)) hxk hxn
    rw [heq, ← h1, ha, hb, ih, Finset.sum_range_succ, add_comm]

lemma isCarath_iUnion_disjoint {α : Type*} {m : MeasureTheory.OuterMeasure α}
    (f : ℕ → Set α) (hf : ∀ n, IsCarath m (f n)) (hd : Pairwise (Disjoint on f)) :
    IsCarath m (⋃ n, f n) ∧ ∀ t : Set α, m (t ∩ ⋃ n, f n) = ∑' n, m (t ∩ f n) := by
  have hsum_le : ∀ t : Set α, (∑' n, m (t ∩ f n)) + m (t \ ⋃ n, f n) ≤ m t := by
    intro t
    rw [ENNReal.tsum_eq_iSup_nat, ENNReal.iSup_add]
    refine iSup_le fun N => ?_
    rw [← isCarath_disjoint_sum f hf hd t N]
    have hsub : t \ (⋃ n, f n) ⊆ t \ (⋃ k ∈ Finset.range N, f k) := by
      intro x ⟨ht, hnot⟩
      refine ⟨ht, fun hx => hnot ?_⟩
      simp only [Set.mem_iUnion, Finset.mem_range] at hx ⊢
      exact ⟨hx.choose, hx.choose_spec.2⟩
    exact (add_le_add_right (m.mono hsub) _).trans (isCarath_biUnion_finset f hf N t)
  have hle_sum : ∀ t : Set α, m (t ∩ ⋃ n, f n) ≤ ∑' n, m (t ∩ f n) := by
    intro t
    rw [Set.inter_iUnion]
    exact MeasureTheory.measure_iUnion_le (fun n => t ∩ f n)
  refine ⟨fun t => (add_le_add_left (hle_sum t) _).trans (hsum_le t), fun t => ?_⟩
  apply le_antisymm (hle_sum t)
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N => ?_
  rw [← isCarath_disjoint_sum f hf hd t N]
  refine m.mono fun x ⟨ht, hx⟩ => ⟨ht, ?_⟩
  simp only [Set.mem_iUnion, Finset.mem_range] at hx ⊢
  exact ⟨hx.choose, hx.choose_spec.2⟩

open Classical in
lemma isCarath_iUnion {α : Type*} {m : MeasureTheory.OuterMeasure α}
    (f : ℕ → Set α) (hf : ∀ n, IsCarath m (f n)) : IsCarath m (⋃ n, f n) := by
  let g : ℕ → Set α := fun n => f n \ ⋃ k ∈ Finset.range n, f k
  have hgm : ∀ n, IsCarath m (g n) := fun n => by
    have hdiff : g n = ((f n)ᶜ ∪ ⋃ k ∈ Finset.range n, f k)ᶜ := by
      ext x; simp [g]
    rw [hdiff]
    exact isCarath_compl (isCarath_union (isCarath_compl (hf n)) (isCarath_biUnion_finset f hf n))
  have hgd : Pairwise (Disjoint on g) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    change Disjoint (g i) (g j)
    rw [Set.disjoint_left]
    intro x hxi hxj
    exact hxj.2 (Set.mem_biUnion (Finset.mem_range.mpr hlt) hxi.1)
  have hunion : (⋃ n, g n) = ⋃ n, f n := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨n, hxn⟩; exact ⟨n, hxn.1⟩
    · intro hx
      refine ⟨Nat.find hx, Nat.find_spec hx, ?_⟩
      simp only [Set.mem_iUnion, Finset.mem_range, not_exists]
      intro k hk hxk
      exact Nat.find_min hx hk hxk
  rw [← hunion]
  exact (isCarath_iUnion_disjoint g hgm hgd).1

/-- Build a `ProbMeas` from an `OuterMeasure` whose Carathéodory sets contain all measurable sets.
-/
def probMeasOfOuter {α : Type*} [MeasurableSpace α]
    (m : MeasureTheory.OuterMeasure α) (huniv : m Set.univ = 1)
    (hcar : ∀ s, MeasurableSet s → IsCarath m s) : ProbMeas α where
  toFun s := m s
  empty := m.empty
  univ := huniv
  m_iUnion f hf hd := by
    have h := (isCarath_iUnion_disjoint f (fun n => hcar (f n) (hf n)) hd).2 Set.univ
    simpa [Set.univ_inter] using h

/-- Cylinder representation `(F, S)` on `∀ i : ι, X i`. -/
abbrev Cyl {ι : Type*} (X : ι → Type*) :=
  Σ F : Finset ι, Set (∀ i : F, X i.val)

/-- Auxiliary definition `cylSet`. -/
def cylSet {ι : Type*} {X : ι → Type*} (C : Cyl X) : Set (∀ i, X i) :=
  {x | (fun i : C.1 => x i.val) ∈ C.2}

open Classical in
/-- Auxiliary definition `cylProb`. -/
noncomputable def cylProb {ι : Type*} {X : ι → Type*}
    [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)]
    (w : ∀ i, ProbMeas (X i)) (C : Cyl X) : ℝ≥0∞ :=
  ∑ y : (∀ i : C.1, X i.val), if y ∈ C.2 then ∏ i : C.1, w i.val {y i} else 0

open Classical in
lemma cylProb_sum_univ {ι : Type*} {X : ι → Type*}
    [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, DiscreteMeasurableSpace (X i)]
    (w : ∀ i, ProbMeas (X i)) (F : Finset ι) :
    ∑ y : (∀ i : F, X i.val), ∏ i : F, w i.val {y i} = 1 := by
  rw [← Fintype.prod_sum (fun (i : F) (v : X i.val) => w i.val {v})]
  refine Finset.prod_eq_one fun i _ => ?_
  have hpart : (⋃ v ∈ (Finset.univ : Finset (X i.val)), ({v} : Set (X i.val))) = Set.univ := by
    ext v; simp
  have hsum := (w i.val).biUnion_finset_disjoint Finset.univ (fun v => ({v} : Set (X i.val)))
    (fun _ _ => MeasurableSet.of_discrete)
    (fun v1 _ v2 _ hne => by change Disjoint _ _; simp [hne])
  rw [hpart, (w i.val).univ] at hsum
  exact hsum.symm

open Classical in
lemma cylProb_refine {ι : Type*} {X : ι → Type*}
    [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, DiscreteMeasurableSpace (X i)]
    (w : ∀ i, ProbMeas (X i)) {F₁ F₂ : Finset ι} (hsub : F₁ ⊆ F₂)
    (S : Set (∀ i : F₁, X i.val)) :
    cylProb w ⟨F₂, {y | (fun i : F₁ => y ⟨i.val, hsub i.property⟩) ∈ S}⟩ = cylProb w ⟨F₁, S⟩ := by
  unfold cylProb
  let e : (∀ i : F₂, X i.val) ≃ (∀ i : F₁, X i.val) × (∀ i : {j : F₂ // j.val ∉ F₁}, X i.val.val) :=
    { toFun := fun y => (fun i => y ⟨i.val, hsub i.property⟩, fun j => y j.val)
      invFun := fun p i => if hi : i.val ∈ F₁ then p.1 ⟨i.val, hi⟩ else p.2 ⟨i, hi⟩
      left_inv := fun y => by ext i; dsimp; split_ifs <;> rfl
      right_inv := fun p => by
        ext i
        · dsimp; exact dite_eq_left i.property
        · dsimp; exact dite_eq_right i.property }
  rw [← Equiv.sum_comp e.symm]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y1 _ => ?_
  have hcond : ∀ y2 : (∀ i : {j : F₂ // j.val ∉ F₁}, X i.val.val),
      ((fun i : F₁ => e.symm (y1, y2) ⟨i.val, hsub i.property⟩) ∈ S) ↔ y1 ∈ S := by
    intro y2
    have heq : (fun i : F₁ => e.symm (y1, y2) ⟨i.val, hsub i.property⟩) = y1 := by
      ext i
      change (if hi : i.val ∈ F₁ then y1 ⟨i.val, hi⟩ else y2 ⟨⟨i.val, hsub i.property⟩, hi⟩) = y1 i
      exact dite_eq_left i.property
    rw [heq]
  simp only [Set.mem_ofPred_eq]
  by_cases hy1 : y1 ∈ S
  · simp_rw [ite_eq_left ((hcond _).mpr hy1), ite_eq_left hy1]
    have hprod : ∀ y2 : (∀ i : {j : F₂ // j.val ∉ F₁}, X i.val.val),
        ∏ i : F₂, w i.val {e.symm (y1, y2) i} =
        (∏ i : F₁, w i.val {y1 i}) * ∏ j : {j : F₂ // j.val ∉ F₁}, w j.val.val {y2 j} := by
      intro y2
      have hsplit := Fintype.prod_subtype_mul_prod_subtype (p := fun i : F₂ => i.val ∈ F₁)
        (f := fun i : F₂ => w i.val {e.symm (y1, y2) i})
      rw [← hsplit]
      congr 1
      · refine Fintype.prod_equiv
          { toFun := fun i : {i : F₂ // i.val ∈ F₁} => ⟨i.val.val, i.property⟩
            invFun := fun i : F₁ => ⟨⟨i.val, hsub i.property⟩, i.property⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl } _ _ fun i => ?_
        have hval : e.symm (y1, y2) i.val = y1 ⟨i.val.val, i.property⟩ := by
          change (if hi : i.val.val ∈ F₁ then y1 ⟨i.val.val, hi⟩ else y2 ⟨i.val, hi⟩) =
            y1 ⟨i.val.val, i.property⟩
          exact dite_eq_left i.property
        rw [hval]; rfl
      · refine Finset.prod_congr rfl fun j _ => ?_
        have hval : e.symm (y1, y2) j.val = y2 j := by
          change (if hi : j.val.val ∈ F₁ then y1 ⟨j.val.val, hi⟩ else y2 ⟨j.val, hi⟩) = y2 j
          exact dite_eq_right j.property
        rw [hval]
    simp_rw [hprod, ← Finset.mul_sum]
    have hsum1 : ∑ y2 : (∀ j : {j : F₂ // j.val ∉ F₁}, X j.val.val),
        ∏ j : {j : F₂ // j.val ∉ F₁}, w j.val.val {y2 j} = 1 := by
      rw [← Fintype.prod_sum (fun (j : {j : F₂ // j.val ∉ F₁}) (v : X j.val.val) =>
        w j.val.val {v})]
      refine Finset.prod_eq_one fun j _ => ?_
      have hpart : (⋃ v ∈ (Finset.univ : Finset (X j.val.val)), ({v} : Set (X j.val.val))) =
        Set.univ := by
        ext v; simp
      have hsum :=
        (w j.val.val).biUnion_finset_disjoint Finset.univ (fun v => ({v} : Set (X j.val.val)))
        (fun _ _ => MeasurableSet.of_discrete)
        (fun v1 _ v2 _ hne => by change Disjoint _ _; simp [hne])
      rw [hpart, (w j.val.val).univ] at hsum
      exact hsum.symm
    rw [hsum1, mul_one]
  · simp_rw [ite_eq_right (fun h => hy1 ((hcond _).mp h)), ite_eq_right hy1, Finset.sum_const_zero]

open Classical in
lemma cylProb_mono_of_subset {ι : Type*} {X : ι → Type*}
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, DiscreteMeasurableSpace (X i)]
    (w : ∀ i, ProbMeas (X i)) {C : Cyl X} {J : Finset ℕ} (D : ℕ → Cyl X)
    (hcov : cylSet C ⊆ ⋃ j ∈ J, cylSet (D j)) :
    cylProb w C ≤ ∑ j ∈ J, cylProb w (D j) := by
  let F : Finset ι := C.1 ∪ J.biUnion (fun j => (D j).1)
  have hCF : C.1 ⊆ F := Finset.subset_union_left
  have hDF : ∀ j ∈ J, (D j).1 ⊆ F := fun j hj =>
    (Finset.subset_biUnion_of_mem (fun j => (D j).1) hj).trans Finset.subset_union_right
  rw [← cylProb_refine w hCF C.2, ← Finset.sum_attach J (fun j => cylProb w (D j))]
  have hDref : ∑ j ∈ J.attach, cylProb w (D j.val) =
      ∑ j ∈ J.attach,
        cylProb w ⟨F,
          {y | (fun i : (D j.val).1 =>
          y ⟨i.val, hDF j.val j.property i.property⟩) ∈ (D j.val).2}⟩ :=
    Finset.sum_congr rfl fun j _ => (cylProb_refine w (hDF j.val j.property) (D j.val).2).symm
  rw [hDref]
  unfold cylProb
  dsimp only
  rw [Finset.sum_comm (s := J.attach) (t := (Finset.univ : Finset (∀ i : F, X i.val)))]
  refine Finset.sum_le_sum fun y _ => ?_
  simp only [Set.mem_ofPred_eq]
  by_cases hy : (fun i : C.1 => y ⟨i.val, hCF i.property⟩) ∈ C.2
  · rw [ite_eq_left hy]
    let x : ∀ i, X i := fun i => if hi : i ∈ F then y ⟨i, hi⟩ else Classical.arbitrary (X i)
    have hxC : x ∈ cylSet C := by
      change (fun i : C.1 => x i.val) ∈ C.2
      convert hy using 1
      ext i; simp [x, hCF i.property]
    have hxU := hcov hxC
    simp only [Set.mem_iUnion] at hxU
    obtain ⟨j, hj, hxDj⟩ := hxU
    have hyj : (fun i : (D j).1 => y ⟨i.val, hDF j hj i.property⟩) ∈ (D j).2 := by
      change (fun i : (D j).1 => x i.val) ∈ (D j).2 at hxDj
      convert hxDj using 1
      ext i; simp [x, hDF j hj i.property]
    calc ∏ i : F, w i.val {y i}
        = (if (fun i : (D j).1 => y ⟨i.val, hDF j hj i.property⟩) ∈ (D j).2 then ∏ i : F,
          w i.val {y i} else 0) :=
          (ite_eq_left hyj).symm
      _ ≤ ∑ j' ∈ J.attach,
        if (fun i : (D j'.val).1 => y ⟨i.val, hDF j'.val j'.property i.property⟩) ∈ (D j'.val).2
            then ∏ i : F, w i.val {y i} else 0 :=
          Finset.single_le_sum (f := fun j' : {j // j ∈ J} =>
            if (fun i : (D j'.val).1 => y ⟨i.val, hDF j'.val j'.property i.property⟩) ∈ (D j'.val).2
            then ∏ i : F, w i.val {y i} else 0) (fun _ _ => zero_le) (Finset.mem_attach J ⟨j, hj⟩)
  · rw [ite_eq_right hy]; exact zero_le

open Classical in
lemma cylProb_inter_add_diff {ι : Type*} {X : ι → Type*}
    [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, DiscreteMeasurableSpace (X i)]
    (w : ∀ i, ProbMeas (X i)) (C D : Cyl X) :
    ∃ (C₁ C₂ : Cyl X),
      cylSet C₁ = cylSet C ∩ cylSet D ∧
      cylSet C₂ = cylSet C \ cylSet D ∧
      cylProb w C₁ + cylProb w C₂ = cylProb w C := by
  let F : Finset ι := C.1 ∪ D.1
  have hCF : C.1 ⊆ F := Finset.subset_union_left
  have hDF : D.1 ⊆ F := Finset.subset_union_right
  let SC : Set (∀ i : F, X i.val) := {y | (fun i : C.1 => y ⟨i.val, hCF i.property⟩) ∈ C.2}
  let SD : Set (∀ i : F, X i.val) := {y | (fun i : D.1 => y ⟨i.val, hDF i.property⟩) ∈ D.2}
  refine ⟨⟨F, SC ∩ SD⟩, ⟨F, SC \ SD⟩, ?_, ?_, ?_⟩
  · ext x; simp only [cylSet, SC, SD, Set.mem_ofPred_eq, Set.mem_inter_iff]
  · ext x; simp only [cylSet, SC, SD, Set.mem_ofPred_eq, Set.mem_sdiff]
  · rw [← cylProb_refine w hCF C.2]
    unfold cylProb
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hC : y ∈ SC <;> by_cases hD : y ∈ SD <;> simp [hC, hD, SC]

/-- Outer measure generated by finite-dimensional cylinder probabilities on `∀ i : ι, X i`. -/
noncomputable def cantorOuter {ι : Type*} {X : ι → Type*}
    [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)]
    (w : ∀ i, ProbMeas (X i)) : MeasureTheory.OuterMeasure (∀ i, X i) where
  measureOf A := ⨅ (C : ℕ → Cyl X) (_ : A ⊆ ⋃ j, cylSet (C j)), ∑' j, cylProb w (C j)
  empty := by
    apply le_antisymm
    · refine (iInf₂_le (f := fun (C : ℕ → Cyl X) (_ : (∅ : Set (∀ i, X i)) ⊆ ⋃ j, cylSet (C j)) =>
        ∑' j, cylProb w (C j)) (fun _ => ⟨∅, ∅⟩) (Set.empty_subset _)).trans ?_
      simp [cylProb]
    · exact zero_le
  mono {A B} hAB := le_iInf₂ fun C hBC => iInf₂_le C (hAB.trans hBC)
  iUnion_nat A _ := by
    by_cases htop : ∑' n,
      (⨅ (C : ℕ → Cyl X) (_ : A n ⊆ ⋃ j, cylSet (C j)), ∑' j, cylProb w (C j)) = ⊤
    · rw [htop]; exact le_top
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      have hne : ∀ n,
        (⨅ (C : ℕ → Cyl X) (_ : A n ⊆ ⋃ j, cylSet (C j)), ∑' j, cylProb w (C j)) ≠ ⊤ :=
        fun n => ne_top_of_le_ne_top htop
          (le_tsum (fun k => ⨅ (C : ℕ → Cyl X) (_ : A k ⊆ ⋃ j, cylSet (C j)),
            ∑' j, cylProb w (C j)) n)
      have hex : ∀ n, ∃ C : ℕ → Cyl X, (A n ⊆ ⋃ j, cylSet (C j)) ∧
          ∑' j, cylProb w (C j) ≤
            (⨅ (C : ℕ → Cyl X) (_ : A n ⊆ ⋃ j, cylSet (C j)), ∑' j, cylProb w (C j)) +
            (ε : ℝ≥0∞) * ((2 ^ (n + 1) : ℕ) : ℝ≥0∞)⁻¹ := by
        intro n
        have hlt : (⨅ (C : ℕ → Cyl X) (_ : A n ⊆ ⋃ j, cylSet (C j)), ∑' j, cylProb w (C j)) <
            (⨅ (C : ℕ → Cyl X) (_ : A n ⊆ ⋃ j, cylSet (C j)), ∑' j, cylProb w (C j)) +
            (ε : ℝ≥0∞) * ((2 ^ (n + 1) : ℕ) : ℝ≥0∞)⁻¹ := by
          refine ENNReal.lt_add_right (hne n) ?_
          exact (ENNReal.mul_pos (ENNReal.coe_ne_zero.mpr hε.ne')
            (ENNReal.inv_ne_zero.mpr (ennreal_two_pow_ne_top (n + 1)))).ne'
        obtain ⟨C, hC⟩ := iInf_lt_iff.mp hlt
        obtain ⟨hcov, hlt'⟩ := iInf_lt_iff.mp hC
        exact ⟨C, hcov, hlt'.le⟩
      choose C hCcov hCsum using hex
      let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
      let D : ℕ → Cyl X := fun k => C (e k).1 (e k).2
      have hDcov : (⋃ n, A n) ⊆ ⋃ k, cylSet (D k) := by
        intro x hx
        simp only [Set.mem_iUnion] at hx ⊢
        obtain ⟨n, hxn⟩ := hx
        have hx2 := hCcov n hxn
        simp only [Set.mem_iUnion] at hx2
        obtain ⟨j, hxj⟩ := hx2
        refine ⟨e.symm (n, j), ?_⟩
        simpa [D] using hxj
      refine (iInf₂_le D hDcov).trans ?_
      have htsum_eq : ∑' k, cylProb w (D k) = ∑' n, ∑' j, cylProb w (C n j) := by
        rw [Equiv.tsum_eq e (fun p : ℕ × ℕ => cylProb w (C p.1 p.2)), tsum_prod']
      rw [htsum_eq]
      calc ∑' n, ∑' j, cylProb w (C n j)
          ≤ ∑' n, ((⨅ (C : ℕ → Cyl X) (_ : A n ⊆ ⋃ j, cylSet (C j)), ∑' j, cylProb w (C j)) +
              (ε : ℝ≥0∞) * ((2 ^ (n + 1) : ℕ) : ℝ≥0∞)⁻¹) := tsum_le_tsum hCsum
        _ = (∑' n, ⨅ (C : ℕ → Cyl X) (_ : A n ⊆ ⋃ j, cylSet (C j)), ∑' j, cylProb w (C j)) +
              (ε : ℝ≥0∞) * ∑' n : ℕ, ((2 ^ (n + 1) : ℕ) : ℝ≥0∞)⁻¹ := by
              rw [tsum_add, ENNReal.tsum_mul_left]
        _ ≤ (∑' n, ⨅ (C : ℕ → Cyl X) (_ : A n ⊆ ⋃ j, cylSet (C j)), ∑' j, cylProb w (C j)) + ε := by
              gcongr
              have hgeom : ∑' n : ℕ, ((2 ^ (n + 1) : ℕ) : ℝ≥0∞)⁻¹ = 1 := by
                have hterm : ∀ n : ℕ,
                  ((2 ^ (n + 1) : ℕ) : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹) ^ n := by
                  intro n
                  rw [pow_succ', Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
                    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
                    ENNReal.inv_pow]
                simp_rw [hterm]
                rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
                have hsub : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
                  have h1 : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := by
                    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
                  exact (ENNReal.eq_sub_of_add_eq (by simp) h1).symm
                rw [hsub, ENNReal.mul_inv_cancel (by simp) (by simp)]
              rw [hgeom, mul_one]

lemma cantorOuter_cylSet {ι : Type*} {X : ι → Type*}
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, DiscreteMeasurableSpace (X i)]
    (w : ∀ i, ProbMeas (X i)) (C : Cyl X) :
    cantorOuter w (cylSet C) = cylProb w C := by
  apply le_antisymm
  · let D : ℕ → Cyl X := fun j => if j = 0 then C else ⟨∅, ∅⟩
    have hcov : cylSet C ⊆ ⋃ j, cylSet (D j) :=
      fun x hx => Set.mem_iUnion.mpr ⟨0, by simpa [D] using hx⟩
    refine (iInf₂_le D hcov).trans ?_
    rw [tsum_eq_single 0]
    · simp [D]
    · intro j hj
      have hDj : D j = ⟨∅, ∅⟩ := ite_eq_right hj
      rw [hDj]; simp [cylProb]
  · refine le_iInf₂ fun D hcov => ?_
    let : ∀ i, TopologicalSpace (X i) := fun _ => ⊥
    have : ∀ i, DiscreteTopology (X i) := fun _ => ⟨rfl⟩
    have hclopen : ∀ E : Cyl X, IsOpen (cylSet E) ∧ IsClosed (cylSet E) := by
      intro E
      have hcont : Continuous (fun x : (∀ i, X i) => fun i : E.1 => x i.val) :=
        continuous_pi fun i => continuous_apply i.val
      exact ⟨isOpen_discrete E.2 |>.preimage hcont, isClosed_discrete E.2 |>.preimage hcont⟩
    have hcomp : IsCompact (cylSet C) := (hclopen C).2.isCompact
    obtain ⟨J, hJcov⟩ := hcomp.elim_finite_subcover (fun j => cylSet (D j))
      (fun j => (hclopen (D j)).1) hcov
    exact (cylProb_mono_of_subset w D hJcov).trans (sum_le_tsum J)

lemma cantorOuter_isCarath_cyl {ι : Type*} {X : ι → Type*}
    [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, DiscreteMeasurableSpace (X i)]
    (w : ∀ i, ProbMeas (X i)) (D : Cyl X) :
    IsCarath (cantorOuter w) (cylSet D) := by
  intro A
  refine le_iInf₂ fun C hAcov => ?_
  choose C1 C2 hC1 hC2 hCsum using fun j => cylProb_inter_add_diff w (C j) D
  have hcov1 : A ∩ cylSet D ⊆ ⋃ j, cylSet (C1 j) := by
    intro x ⟨hxA, hxD⟩
    obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp (hAcov hxA)
    exact Set.mem_iUnion.mpr ⟨j, by rw [hC1 j]; exact ⟨hxj, hxD⟩⟩
  have hcov2 : A \ cylSet D ⊆ ⋃ j, cylSet (C2 j) := by
    intro x ⟨hxA, hxD⟩
    obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp (hAcov hxA)
    exact Set.mem_iUnion.mpr ⟨j, by rw [hC2 j]; exact ⟨hxj, hxD⟩⟩
  calc cantorOuter w (A ∩ cylSet D) + cantorOuter w (A \ cylSet D)
      ≤ (∑' j, cylProb w (C1 j)) + (∑' j, cylProb w (C2 j)) :=
        add_le_add (iInf₂_le C1 hcov1) (iInf₂_le C2 hcov2)
    _ = ∑' j, (cylProb w (C1 j) + cylProb w (C2 j)) := tsum_add.symm
    _ = ∑' j, cylProb w (C j) := tsum_congr hCsum

open Classical in
/-- The σ-algebra on `∀ i, X i` is generated by finite-box cylinders `Set.pi F t`. -/
lemma isPiSystem_finset_pi {ι : Type*} {X : ι → Type*} :
    IsPiSystem (Set.range fun p : Finset ι × (∀ i, Set (X i)) => (p.1 : Set ι).pi p.2) := by
  rintro _ ⟨⟨F1, t1⟩, rfl⟩ _ ⟨⟨F2, t2⟩, rfl⟩ _
  refine ⟨⟨F1 ∪ F2, fun i =>
    (if i ∈ F1 then t1 i else Set.univ) ∩ (if i ∈ F2 then t2 i else Set.univ)⟩, ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_union]
  constructor
  · intro h
    refine ⟨fun i hi1 => ?_, fun i hi2 => ?_⟩
    · have := (h i (Or.inl hi1)).1; simpa [hi1] using this
    · have := (h i (Or.inr hi2)).2; simpa [hi2] using this
  · rintro ⟨h1, h2⟩ i (hi1 | hi2)
    · refine ⟨by simp [hi1, h1 i hi1], ?_⟩
      by_cases h : i ∈ F2 <;> simp [h, h2]
    · refine ⟨?_, by simp [hi2, h2 i hi2]⟩
      by_cases h : i ∈ F1 <;> simp [h, h1]

open Classical in
lemma generateFrom_finset_pi {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, DiscreteMeasurableSpace (X i)] :
    (MeasurableSpace.pi : MeasurableSpace (∀ i, X i)) =
      MeasurableSpace.generateFrom
        (Set.range fun p : Finset ι × (∀ i, Set (X i)) => (p.1 : Set ι).pi p.2) := by
  apply le_antisymm
  · refine iSup_le fun i => MeasurableSpace.comap_le_iff_le_map.mpr fun s _ => ?_
    refine MeasurableSpace.measurableSet_generateFrom ?_
    refine ⟨⟨{i}, fun j => if h : j = i then h ▸ s else Set.univ⟩, ?_⟩
    ext x; simp
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨⟨F, t⟩, rfl⟩
    exact MeasurableSet.pi F.countable_toSet fun i _ => MeasurableSet.of_discrete

/-- Compact Cantor infinite-product probability measure on `∀ i : ι, X i` for any index type `ι`
and finite discrete coordinate spaces `X i`. -/
noncomputable def cantorProb {ι : Type*} {X : ι → Type*}
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, DiscreteMeasurableSpace (X i)]
    (w : ∀ i, ProbMeas (X i)) : ProbMeas (∀ i, X i) :=
  probMeasOfOuter (cantorOuter w)
    (by
      have huniv : (Set.univ : Set (∀ i, X i)) = cylSet ⟨∅, Set.univ⟩ := by ext x; simp [cylSet]
      rw [huniv, cantorOuter_cylSet w ⟨∅, Set.univ⟩]
      simp [cylProb])
    (by
      have hcar_alg : MeasurableSpace.pi ≤
          { MeasurableSet' := IsCarath (cantorOuter w)
            measurableSet_empty := isCarath_empty (cantorOuter w)
            measurableSet_compl := fun _ hs => isCarath_compl hs
            measurableSet_iUnion := fun f hf => isCarath_iUnion f hf } := by
        rw [generateFrom_finset_pi]
        refine MeasurableSpace.generateFrom_le ?_
        rintro _ ⟨⟨F, t⟩, rfl⟩
        have hcyl : (F : Set ι).pi t = cylSet ⟨F, Set.univ.pi fun i : F => t i.val⟩ := by
          ext x; simp [cylSet]
        change IsCarath (cantorOuter w) ((F : Set ι).pi t)
        rw [hcyl]
        exact cantorOuter_isCarath_cyl w _
      exact fun s hs => hcar_alg s hs)

open Classical in
lemma cantorProb_pi {ι : Type*} {X : ι → Type*}
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, DiscreteMeasurableSpace (X i)]
    (w : ∀ i, ProbMeas (X i)) (F : Finset ι) (t : ∀ i, Set (X i)) :
    cantorProb w ((F : Set ι).pi t) = ∏ i ∈ F, w i (t i) := by
  have hcyl : (F : Set ι).pi t = cylSet ⟨F, Set.univ.pi fun i : F => t i.val⟩ := by
    ext x; simp [cylSet]
  change cantorOuter w ((F : Set ι).pi t) = ∏ i ∈ F, w i (t i)
  rw [hcyl, cantorOuter_cylSet w]
  unfold cylProb
  have hprod : ∑ y : (∀ i : F, X i.val),
      (if y ∈ Set.univ.pi (fun i : F => t i.val) then ∏ i : F, w i.val {y i} else 0) =
      ∏ i : F, ∑ v : X i.val, (if v ∈ t i.val then w i.val {v} else 0) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : ∀ i : F, y i ∈ t i.val
    · have hy' : y ∈ Set.univ.pi fun i : F => t i.val := fun i _ => hy i
      rw [ite_eq_left hy']
      exact Finset.prod_congr rfl fun i _ => (ite_eq_left (hy i)).symm
    · have hy' : y ∉ Set.univ.pi fun i : F => t i.val := fun h => hy fun i => h i (Set.mem_univ i)
      rw [ite_eq_right hy']
      push Not at hy
      obtain ⟨i0, hi0⟩ := hy
      exact (Finset.prod_eq_zero (Finset.mem_univ i0) (ite_eq_right hi0)).symm
  rw [hprod, ← Finset.prod_attach F (fun i => w i (t i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  have heq : t i.val = ⋃ v ∈ (Finset.univ : Finset (X i.val)).filter (· ∈ t i.val),
    ({v} : Set (X i.val)) := by
    ext v; simp
  conv_rhs => rw [heq]
  rw [(w i.val).biUnion_finset_disjoint _ (fun v => ({v} : Set (X i.val)))
    (fun _ _ => MeasurableSet.of_discrete)
    (fun v1 _ v2 _ hne => by change Disjoint _ _; simp [hne])]
  rw [Finset.sum_filter]

/-- Splitting `cantorProb` along any deterministic predicate `p : ι → Prop`. -/
lemma cantorProb_split_pred {ι : Type*} {X : ι → Type*}
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, DiscreteMeasurableSpace (X i)]
    (w : ∀ i, ProbMeas (X i)) (p : ι →
      Prop) [DecidablePred p] {E : Set (∀ i, X i)} (hE : MeasurableSet E) :
    cantorProb w E =
      (prodProb (cantorProb (fun i : {i // p i} => w i.val))
        (cantorProb (fun i : {i // ¬ p i} => w i.val))).map
        (MeasurableEquiv.piEquivPiSubtypeProd X p).symm
        (MeasurableEquiv.piEquivPiSubtypeProd X p).symm.measurable E := by
  refine ProbMeas.ext_of_piSystem generateFrom_finset_pi isPiSystem_finset_pi ?_ E hE
  rintro _ ⟨⟨F, t⟩, rfl⟩
  rw [cantorProb_pi w F t]
  let F1 : Finset {i // p i} := F.subtype p
  let F2 : Finset {i // ¬ p i} := F.subtype (fun i => ¬ p i)
  have hpre : (MeasurableEquiv.piEquivPiSubtypeProd X p).symm ⁻¹' ((F : Set ι).pi t) =
      ((F1 : Set {i // p i}).pi (fun i => t i.val)) ×ˢ
      ((F2 : Set {i // ¬ p i}).pi (fun i => t i.val)) := by
    ext ⟨x1, x2⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, F1, F2,
      Finset.mem_subtype, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
    constructor
    · intro h
      exact ⟨fun i hi => by simpa [Equiv.piEquivPiSubtypeProd, i.property] using h i.val hi,
             fun i hi => by simpa [Equiv.piEquivPiSubtypeProd, i.property] using h i.val hi⟩
    · rintro ⟨h1, h2⟩ i hi
      by_cases hp : p i
      · simpa [Equiv.piEquivPiSubtypeProd, hp] using h1 ⟨i, hp⟩ hi
      · simpa [Equiv.piEquivPiSubtypeProd, hp] using h2 ⟨i, hp⟩ hi
  change ∏ i ∈ F, w i (t i) = prodProb _ _ ((MeasurableEquiv.piEquivPiSubtypeProd X p).symm ⁻¹' _)
  rw [hpre, prodProb_prod _ _
    (MeasurableSet.pi F1.countable_toSet fun _ _ => MeasurableSet.of_discrete)
    (MeasurableSet.pi F2.countable_toSet fun _ _ => MeasurableSet.of_discrete),
    cantorProb_pi, cantorProb_pi]
  have hsplit := Finset.prod_filter_mul_prod_filter_not F p (fun i => w i (t i))
  rw [← hsplit]
  congr 1
  · refine Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).2⟩)
      (fun i hi => Finset.mem_subtype.mpr (Finset.mem_filter.mp hi).1)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun j hj => ⟨j.val, Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hj, j.property⟩, rfl⟩)
      (fun _ _ => rfl)
  · refine Finset.prod_bij (fun i hi => ⟨i, (Finset.mem_filter.mp hi).2⟩)
      (fun i hi => Finset.mem_subtype.mpr (Finset.mem_filter.mp hi).1)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun j hj => ⟨j.val, Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hj, j.property⟩, rfl⟩)
      (fun _ _ => rfl)

/-- Reindexing `cantorProb` along an equivalence `e : α ≃ ι`. -/
lemma cantorProb_reindexing {α ι : Type*} {X : Type*}
    [Fintype X] [Nonempty X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (w : ι → ProbMeas X) (e : α ≃ ι) {E : Set (ι → X)} (hE : MeasurableSet E) :
    cantorProb w E =
      (cantorProb (fun a : α => w (e a))).map (fun f i => f (e.symm i))
        (measurable_pi_iff.mpr fun i => measurable_pi_apply (e.symm i)) E := by
  refine ProbMeas.ext_of_piSystem generateFrom_finset_pi isPiSystem_finset_pi ?_ E hE
  rintro _ ⟨⟨F, t⟩, rfl⟩
  rw [cantorProb_pi w F t]
  change ∏ i ∈ F,
    w i (t i) = cantorProb (fun a => w (e a)) ((fun f i => f (e.symm i)) ⁻¹' (F : Set ι).pi t)
  have hpre : (fun f : α → X => fun i : ι => f (e.symm i)) ⁻¹' ((F : Set ι).pi t) =
      ((F.map e.symm.toEmbedding : Finset α) : Set α).pi (fun a => t (e a)) := by
    ext f
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro h a ⟨i, hi, rfl⟩
      simpa using h i hi
    · intro h i hi
      simpa using h (e.symm i) ⟨i, hi, rfl⟩
  rw [hpre, cantorProb_pi]
  rw [Finset.prod_map]
  refine Finset.prod_congr rfl fun i _ => by simp

/-- On an infinite index set, if each coordinate singleton has probability `≤ 1/2`,
every point singleton in the product space has probability `0`. -/
lemma cantorProb_singleton_eq_zero {ι : Type*} [Infinite ι] {X : ι → Type*}
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, DiscreteMeasurableSpace (X i)]
    (w : ∀ i, ProbMeas (X i)) (x : ∀ i, X i) (hw : ∀ i, w i {x i} ≤ (2 : ℝ≥0∞)⁻¹) :
    ∀ _hms : MeasurableSet ({x} : Set (∀ i, X i)), cantorProb w {x} = 0 := by
  intro hms
  apply le_antisymm _ (zero_le)
  refine le_of_forall_add_inv_two_pow fun n => ?_
  rw [zero_add]
  obtain ⟨F, hF⟩ := Infinite.exists_subset_card_eq ι n
  have hsub : ({x} : Set (∀ i, X i)) ⊆ (F : Set ι).pi (fun i => {x i}) := by
    intro y hy; rw [Set.mem_singleton_iff] at hy; subst hy; intro i _; rfl
  have hmeasF : MeasurableSet ((F : Set ι).pi (fun i => {x i})) :=
    MeasurableSet.pi F.countable_toSet fun _ _ => MeasurableSet.of_discrete
  calc cantorProb w {x}
      ≤ cantorProb w ((F : Set ι).pi (fun i => {x i})) := (cantorProb w).mono hms hmeasF hsub
    _ = ∏ i ∈ F, w i {x i} := cantorProb_pi w F (fun i => {x i})
    _ ≤ ∏ _i ∈ F, (2 : ℝ≥0∞)⁻¹ := Finset.prod_le_prod fun i _ => hw i
    _ = ((2 : ℝ≥0∞)⁻¹) ^ n := by rw [Finset.prod_const, hF]
    _ = ((2 ^ n : ℕ) : ℝ≥0∞)⁻¹ := by rw [Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_pow]

end CantorProduct

/-! ### Section 3: Dyadic Real Expansions, Uniform `[0, 1]` and `[-1/2, 1/2]` Laws, Shift-TV
Bound, and Unit-Cube Integral -/

/-- Infinite binary shift space `𝔽_2^ℕ`. -/
abbrev ShiftSpace : Type := ℕ → ZMod 2

/-- Fair coin-flip probability measure on `ShiftSpace = ℕ → ZMod 2`. -/
noncomputable def shiftMeasure : ProbMeas ShiftSpace :=
  cantorProb fun _ : ℕ => ProbMeas.uniformFintype (ZMod 2)

/-- Real number in `[0, 1]` with binary expansion `∑_{ℓ=0}^∞ b_ℓ 2^{-(ℓ+1)}`. -/
noncomputable def dyadicReal (bits : ℕ → ZMod 2) : ℝ :=
  ∑' ℓ : ℕ, ((bits ℓ).val : ℝ) * ((2 : ℝ)⁻¹) ^ (ℓ + 1)

lemma zmod2_val_eq_zero_or_one (z : ZMod 2) : z.val = 0 ∨ z.val = 1 := by
  have hlt : z.val < 2 := z.val_lt
  omega

lemma zmod2_val_le_one (z : ZMod 2) : (z.val : ℝ) ≤ 1 := by
  rcases zmod2_val_eq_zero_or_one z with h | h <;> simp [h]

lemma zmod2_val_nonneg (z : ZMod 2) : (0 : ℝ) ≤ (z.val : ℝ) :=
  Nat.cast_nonneg _

lemma summable_inv_two_pow_succ : Summable (fun ℓ : ℕ => ((2 : ℝ)⁻¹) ^ (ℓ + 1)) := by
  have h : (fun ℓ : ℕ => ((2 : ℝ)⁻¹) ^ (ℓ + 1)) = fun ℓ => (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹) ^ ℓ := by
    ext ℓ; rw [pow_succ']
  rw [h]
  exact (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _

lemma tsum_inv_two_pow_succ : ∑' ℓ : ℕ, ((2 : ℝ)⁻¹) ^ (ℓ + 1) = 1 := by
  have h : (fun ℓ : ℕ => ((2 : ℝ)⁻¹) ^ (ℓ + 1)) = fun ℓ => (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹) ^ ℓ := by
    ext ℓ; rw [pow_succ']
  rw [h, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
  norm_num

lemma tsum_inv_two_pow_tail (m : ℕ) :
    ∑' j : ℕ, ((2 : ℝ)⁻¹) ^ (m + j + 1) = ((2 : ℝ)⁻¹) ^ m := by
  have h : (fun j : ℕ => ((2 : ℝ)⁻¹) ^ (m + j + 1)) =
      fun j => ((2 : ℝ)⁻¹) ^ m * ((2 : ℝ)⁻¹) ^ (j + 1) := by
    ext j; rw [add_assoc, pow_add]
  rw [h, tsum_mul_left, tsum_inv_two_pow_succ, mul_one]

lemma summable_dyadicTerm (bits : ℕ → ZMod 2) :
    Summable (fun ℓ : ℕ => ((bits ℓ).val : ℝ) * ((2 : ℝ)⁻¹) ^ (ℓ + 1)) := by
  refine Summable.of_nonneg_of_le (fun ℓ => by positivity) (fun ℓ => ?_) summable_inv_two_pow_succ
  calc ((bits ℓ).val : ℝ) * ((2 : ℝ)⁻¹) ^ (ℓ + 1)
      ≤ 1 * ((2 : ℝ)⁻¹) ^ (ℓ + 1) := mul_le_mul_of_nonneg_right (zmod2_val_le_one _) (by positivity)
    _ = ((2 : ℝ)⁻¹) ^ (ℓ + 1) := one_mul _

lemma dyadicReal_nonneg (bits : ℕ → ZMod 2) : 0 ≤ dyadicReal bits :=
  tsum_nonneg fun ℓ => by positivity

lemma dyadicReal_le_one (bits : ℕ → ZMod 2) : dyadicReal bits ≤ 1 := by
  rw [← tsum_inv_two_pow_succ]
  refine (summable_dyadicTerm bits).tsum_le_tsum (fun ℓ => ?_) summable_inv_two_pow_succ
  calc ((bits ℓ).val : ℝ) * ((2 : ℝ)⁻¹) ^ (ℓ + 1)
      ≤ 1 * ((2 : ℝ)⁻¹) ^ (ℓ + 1) := mul_le_mul_of_nonneg_right (zmod2_val_le_one _) (by positivity)
    _ = ((2 : ℝ)⁻¹) ^ (ℓ + 1) := one_mul _

lemma dyadicReal_eq_one_iff (bits : ℕ → ZMod 2) :
    dyadicReal bits = 1 ↔ ∀ ℓ, bits ℓ = 1 := by
  constructor
  · intro h ℓ
    by_contra hne
    have h0 : (bits ℓ).val = 0 := by
      rcases zmod2_val_eq_zero_or_one (bits ℓ) with hv | hv
      · exact hv
      · exfalso; apply hne
        have : (bits ℓ).val = (1 : ZMod 2).val := hv
        exact ZMod.val_injective 2 this
    have hlt : dyadicReal bits < ∑' k : ℕ, ((2 : ℝ)⁻¹) ^ (k + 1) := by
      refine Summable.tsum_lt_tsum (i :=
        ℓ) (fun k => ?_) ?_ (summable_dyadicTerm bits) summable_inv_two_pow_succ
      · calc ((bits k).val : ℝ) * ((2 : ℝ)⁻¹) ^ (k + 1)
            ≤ 1 * ((2 : ℝ)⁻¹) ^ (k + 1) := mul_le_mul_of_nonneg_right (zmod2_val_le_one _) (by
              positivity)
          _ = ((2 : ℝ)⁻¹) ^ (k + 1) := one_mul _
      · simp only [h0, Nat.cast_zero, zero_mul]; positivity
    rw [tsum_inv_two_pow_succ] at hlt
    linarith
  · intro h
    unfold dyadicReal
    have h1 : ∀ ℓ, ((bits ℓ).val : ℝ) * ((2 : ℝ)⁻¹) ^ (ℓ + 1) = ((2 : ℝ)⁻¹) ^ (ℓ + 1) := by
      intro ℓ; rw [h ℓ, ZMod.val_one]; simp
    simp_rw [h1]
    exact tsum_inv_two_pow_succ

lemma dyadicReal_lt_one_iff (bits : ℕ → ZMod 2) :
    dyadicReal bits < 1 ↔ bits ≠ fun _ => 1 := by
  rw [lt_iff_le_and_ne]
  constructor
  · rintro ⟨_, hne⟩ heq; exact hne ((dyadicReal_eq_one_iff bits).mpr (fun ℓ => congr_fun heq ℓ))
  · intro hne
    refine ⟨dyadicReal_le_one bits, fun heq => hne (funext ((dyadicReal_eq_one_iff bits).mp heq))⟩

/-- Binary-expansion uniqueness: if two distinct bit sequences have the same `dyadicReal`,
then one is eventually `0` and the other is eventually `1`. -/
lemma dyadicReal_eq_imp_eventually_const {b₁ b₂ : ℕ → ZMod 2}
    (hne : b₁ ≠ b₂) (heq : dyadicReal b₁ = dyadicReal b₂) :
    ∃ n₀ : ℕ, ((∀ ℓ > n₀, b₁ ℓ = 0) ∧ (∀ ℓ > n₀, b₂ ℓ = 1)) ∨
              ((∀ ℓ > n₀, b₁ ℓ = 1) ∧ (∀ ℓ > n₀, b₂ ℓ = 0)) := by
  have hex : ∃ ℓ, b₁ ℓ ≠ b₂ ℓ := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  let n₀ := Nat.find hex
  have hspec : b₁ n₀ ≠ b₂ n₀ := Nat.find_spec hex
  have hmin : ∀ ℓ < n₀, b₁ ℓ = b₂ ℓ := fun ℓ hℓ => by
    by_contra h; exact Nat.find_min hex hℓ h
  -- Helper: assuming `b₁ n₀ = 1` and `b₂ n₀ = 0`, prove `∀ ℓ > n₀, b₁ ℓ = 0 ∧ b₂ ℓ = 1`
  have hdir : ∀ (u v : ℕ → ZMod 2), (∀ ℓ < n₀, u ℓ = v ℓ) → u n₀ = 1 → v n₀ = 0 →
      dyadicReal u = dyadicReal v → (∀ ℓ > n₀, u ℓ = 0) ∧ (∀ ℓ > n₀, v ℓ = 1) := by
    intro u v hpre hu1 hv0 huv
    have hsplit_u := (summable_dyadicTerm u).sum_add_tsum_nat_add (n₀ + 1)
    have hsplit_v := (summable_dyadicTerm v).sum_add_tsum_nat_add (n₀ + 1)
    have hsum_eq : ∑ ℓ ∈ Finset.range n₀, ((u ℓ).val : ℝ) * ((2 : ℝ)⁻¹) ^ (ℓ + 1) =
        ∑ ℓ ∈ Finset.range n₀, ((v ℓ).val : ℝ) * ((2 : ℝ)⁻¹) ^ (ℓ + 1) :=
      Finset.sum_congr rfl fun ℓ hℓ => by rw [hpre ℓ (Finset.mem_range.mp hℓ)]
    have htail_eq : ((2 : ℝ)⁻¹) ^ (n₀ + 1) +
        ∑' j : ℕ, ((u (j + (n₀ + 1))).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + (n₀ + 1) + 1) =
        ∑' j : ℕ, ((v (j + (n₀ + 1))).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + (n₀ + 1) + 1) := by
      have hu' : dyadicReal u = (∑ ℓ ∈ Finset.range n₀, ((u ℓ).val : ℝ) * ((2 : ℝ)⁻¹) ^ (ℓ + 1)) +
          ((2 : ℝ)⁻¹) ^ (n₀ + 1) +
          ∑' j : ℕ, ((u (j + (n₀ + 1))).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + (n₀ + 1) + 1) := by
        unfold dyadicReal
        rw [← hsplit_u, Finset.sum_range_succ, hu1, ZMod.val_one]; simp [add_assoc]
      have hv' : dyadicReal v = (∑ ℓ ∈ Finset.range n₀, ((v ℓ).val : ℝ) * ((2 : ℝ)⁻¹) ^ (ℓ + 1)) +
          ∑' j : ℕ, ((v (j + (n₀ + 1))).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + (n₀ + 1) + 1) := by
        unfold dyadicReal
        rw [← hsplit_v, Finset.sum_range_succ, hv0]; simp
      linarith
    have htu_nn : 0 ≤ ∑' j : ℕ, ((u (j + (n₀ + 1))).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + (n₀ + 1) + 1) :=
      tsum_nonneg fun j => by positivity
    have htv_le : ∑' j : ℕ, ((v (j + (n₀ + 1))).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + (n₀ + 1) + 1) ≤
        ((2 : ℝ)⁻¹) ^ (n₀ + 1) := by
      have hs1 :
        Summable (fun j : ℕ => ((v (j + (n₀ + 1))).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + (n₀ + 1) + 1)) :=
        (summable_dyadicTerm v).comp_injective (add_left_injective (n₀ + 1))
      have hs2 : Summable (fun j : ℕ => ((2 : ℝ)⁻¹) ^ (n₀ + 1 + j + 1)) :=
        summable_inv_two_pow_succ.comp_injective (add_right_injective (n₀ + 1))
      calc ∑' j : ℕ, ((v (j + (n₀ + 1))).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + (n₀ + 1) + 1)
          ≤ ∑' j : ℕ, ((2 : ℝ)⁻¹) ^ (n₀ + 1 + j + 1) := by
            refine hs1.tsum_le_tsum (fun j => ?_) hs2
            have hpow : j + (n₀ + 1) + 1 = n₀ + 1 + j + 1 := by omega
            rw [hpow]
            calc ((v (j + (n₀ + 1))).val : ℝ) * ((2 : ℝ)⁻¹) ^ (n₀ + 1 + j + 1)
                ≤ 1 * ((2 : ℝ)⁻¹) ^ (n₀ + 1 + j + 1) :=
                  mul_le_mul_of_nonneg_right (zmod2_val_le_one _) (by positivity)
              _ = ((2 : ℝ)⁻¹) ^ (n₀ + 1 + j + 1) := one_mul _
        _ = ((2 : ℝ)⁻¹) ^ (n₀ + 1) := tsum_inv_two_pow_tail (n₀ + 1)
    have htu_zero : ∑' j : ℕ,
      ((u (j + (n₀ + 1))).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + (n₀ + 1) + 1) = 0 := by
      linarith
    have htv_eq : ∑' j : ℕ, ((v (j + (n₀ + 1))).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + (n₀ + 1) + 1) =
        ((2 : ℝ)⁻¹) ^ (n₀ + 1) := by linarith
    constructor
    · intro ℓ hℓ
      obtain ⟨j, rfl⟩ : ∃ j, ℓ = j + (n₀ + 1) := ⟨ℓ - (n₀ + 1), by omega⟩
      have hterm0 : ((u (j + (n₀ + 1))).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + (n₀ + 1) + 1) = 0 := by
        have hle := ((summable_dyadicTerm u).comp_injective (add_left_injective (n₀ + 1))).le_tsum j
          (fun k _ => mul_nonneg (Nat.cast_nonneg _) (by positivity))
        have hnn : 0 ≤ ((u (j + (n₀ + 1))).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + (n₀ + 1) + 1) :=
          mul_nonneg (Nat.cast_nonneg _) (by positivity)
        have hle' : ((u (j + (n₀ + 1))).val : ℝ) * ((2 : ℝ)⁻¹) ^ (j + (n₀ + 1) + 1) ≤
            ∑' i : ℕ, ((u (i + (n₀ + 1))).val : ℝ) * ((2 : ℝ)⁻¹) ^ (i + (n₀ + 1) + 1) := hle
        linarith
      have hval0 : ((u (j + (n₀ + 1))).val : ℝ) = 0 :=
        (mul_eq_zero.mp hterm0).resolve_right (by positivity)
      exact ZMod.val_injective 2 (by exact_mod_cast hval0)
    · intro ℓ hℓ
      obtain ⟨j, rfl⟩ : ∃ j, ℓ = j + (n₀ + 1) := ⟨ℓ - (n₀ + 1), by omega⟩
      by_contra hne1
      have h0 : (v (j + (n₀ + 1))).val = 0 := by
        rcases zmod2_val_eq_zero_or_one (v (j + (n₀ + 1))) with hv | hv
        · exact hv
        · exact (hne1 (ZMod.val_injective 2 hv)).elim
      have hs1 :
        Summable (fun i : ℕ => ((v (i + (n₀ + 1))).val : ℝ) * ((2 : ℝ)⁻¹) ^ (i + (n₀ + 1) + 1)) :=
        (summable_dyadicTerm v).comp_injective (add_left_injective (n₀ + 1))
      have hs2 : Summable (fun i : ℕ => ((2 : ℝ)⁻¹) ^ (n₀ + 1 + i + 1)) :=
        summable_inv_two_pow_succ.comp_injective (add_right_injective (n₀ + 1))
      have hlt : ∑' i : ℕ, ((v (i + (n₀ + 1))).val : ℝ) * ((2 : ℝ)⁻¹) ^ (i + (n₀ + 1) + 1) <
          ∑' i : ℕ, ((2 : ℝ)⁻¹) ^ (n₀ + 1 + i + 1) := by
        refine Summable.tsum_lt_tsum (i := j) (fun i => ?_) ?_ hs1 hs2
        · have hpow : i + (n₀ + 1) + 1 = n₀ + 1 + i + 1 := by omega
          rw [hpow]
          calc ((v (i + (n₀ + 1))).val : ℝ) * ((2 : ℝ)⁻¹) ^ (n₀ + 1 + i + 1)
              ≤ 1 * ((2 : ℝ)⁻¹) ^ (n₀ + 1 + i + 1) :=
                mul_le_mul_of_nonneg_right (zmod2_val_le_one _) (by positivity)
            _ = ((2 : ℝ)⁻¹) ^ (n₀ + 1 + i + 1) := one_mul _
        · simp only [h0, Nat.cast_zero, zero_mul]; positivity
      rw [tsum_inv_two_pow_tail (n₀ + 1)] at hlt
      linarith
  rcases zmod2_val_eq_zero_or_one (b₁ n₀) with h1 | h1 <;>
    rcases zmod2_val_eq_zero_or_one (b₂ n₀) with h2 | h2
  · exact (hspec (ZMod.val_injective 2 (h1.trans h2.symm))).elim
  · have hb1 : b₁ n₀ = 0 := ZMod.val_injective 2 h1
    have hb2 : b₂ n₀ = 1 := ZMod.val_injective 2 h2
    have h := hdir b₂ b₁ (fun ℓ hℓ => (hmin ℓ hℓ).symm) hb2 hb1 heq.symm
    exact ⟨n₀, Or.inr ⟨h.2, h.1⟩⟩
  · have hb1 : b₁ n₀ = 1 := ZMod.val_injective 2 h1
    have hb2 : b₂ n₀ = 0 := ZMod.val_injective 2 h2
    exact ⟨n₀, Or.inl (hdir b₁ b₂ hmin hb1 hb2 heq)⟩
  · exact (hspec (ZMod.val_injective 2 (h1.trans h2.symm))).elim

/-- Every real number has at most two binary expansions in `ℕ → ZMod 2`. -/
lemma dyadicReal_fiber_finite (a : ℝ) : {b : ℕ → ZMod 2 | dyadicReal b = a}.Finite := by
  by_cases h1 : ∃ b₁ : ℕ → ZMod 2, dyadicReal b₁ = a
  · obtain ⟨b₁, hb1⟩ := h1
    by_cases h2 : ∃ b₂ : ℕ → ZMod 2, dyadicReal b₂ = a ∧ b₂ ≠ b₁
    · obtain ⟨b₂, hb2, hne12⟩ := h2
      have hsub : {b : ℕ → ZMod 2 | dyadicReal b = a} ⊆ ({b₁, b₂} : Set (ℕ → ZMod 2)) := by
        intro b₃ hb3
        by_cases h31 : b₃ = b₁
        · exact Or.inl h31
        · by_cases h32 : b₃ = b₂
          · exact Or.inr h32
          · exfalso
            obtain ⟨n12, h12⟩ := dyadicReal_eq_imp_eventually_const hne12 (hb2.trans hb1.symm)
            obtain ⟨n31, h31'⟩ := dyadicReal_eq_imp_eventually_const h31 (hb3.trans hb1.symm)
            obtain ⟨n32, h32'⟩ := dyadicReal_eq_imp_eventually_const h32 (hb3.trans hb2.symm)
            let N := max n12 (max n31 n32) + 1
            have hN12 : n12 < N := by omega
            have hN31 : n31 < N := by omega
            have hN32 : n32 < N := by omega
            have h01 : (0 : ZMod 2) ≠ 1 := by decide
            rcases h12 with ⟨h2z, h1o⟩ | ⟨h2o, h1z⟩
            · rcases h31' with ⟨h3z, _⟩ | ⟨_, h1z'⟩
              · rcases h32' with ⟨_, h2o'⟩ | ⟨h3o, _⟩
                · exact h01 ((h2z N hN12).symm.trans (h2o' N hN32))
                · exact h01 ((h3z N hN31).symm.trans (h3o N hN32))
              · exact h01 ((h1z' N hN31).symm.trans (h1o N hN12))
            · rcases h31' with ⟨_, h1o'⟩ | ⟨h3o, _⟩
              · exact h01 ((h1z N hN12).symm.trans (h1o' N hN31))
              · rcases h32' with ⟨h3z', _⟩ | ⟨_, h2z'⟩
                · exact h01 ((h3z' N hN32).symm.trans (h3o N hN31))
                · exact h01 ((h2z' N hN32).symm.trans (h2o N hN12))
      exact (Set.finite_singleton b₂ |>.insert b₁).subset hsub
    · push Not at h2
      have hsub : {b : ℕ → ZMod 2 | dyadicReal b = a} ⊆ ({b₁} : Set (ℕ → ZMod 2)) :=
        fun b hb => by rw [Set.mem_singleton_iff]; exact h2 b hb
      exact (Set.finite_singleton b₁).subset hsub
  · push Not at h1
    have hempty : {b : ℕ → ZMod 2 | dyadicReal b = a} = ∅ := by
      ext b; simp [h1 b]
    rw [hempty]; exact Set.finite_empty

/-- `borelMS ℝ` is generated by open intervals `Ioo a b`. -/
lemma isPiSystem_Ioo_real :
    IsPiSystem (Set.range fun p : ℝ × ℝ => Set.Ioo p.1 p.2) := by
  rintro _ ⟨⟨a1, b1⟩, rfl⟩ _ ⟨⟨a2, b2⟩, rfl⟩ _
  exact ⟨⟨max a1 a2, min b1 b2⟩, by ext x; simp; tauto⟩

lemma generateFrom_Ioo_real :
    (borelMS ℝ) = MeasurableSpace.generateFrom (Set.range fun p : ℝ × ℝ => Set.Ioo p.1 p.2) := by
  apply le_antisymm
  · refine MeasurableSpace.generateFrom_le fun s hs => ?_
    have hs' : IsOpen s := hs
    let Q := {q : ℚ × ℚ | Set.Ioo (q.1 : ℝ) (q.2 : ℝ) ⊆ s}
    have heq : s = ⋃ q ∈ Q, Set.Ioo (q.1 : ℝ) (q.2 : ℝ) := by
      ext x
      constructor
      · intro hx
        rw [Metric.isOpen_iff] at hs'
        obtain ⟨ε, hε, hball⟩ := hs' x hx
        obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (sub_lt_self x hε)
        obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (lt_add_of_pos_right x hε)
        refine Set.mem_biUnion (x := (a, b)) (fun y hy => hball ?_) ⟨ha2, hb1⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      · rintro ⟨_, ⟨q, rfl⟩, _, ⟨hq, rfl⟩, hx⟩; exact hq hx
    rw [heq]
    exact MeasurableSet.biUnion (Set.to_countable Q) fun q _ =>
      MeasurableSpace.measurableSet_generateFrom ⟨((q.1 : ℝ), (q.2 : ℝ)), rfl⟩
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨⟨a, b⟩, rfl⟩
    exact measurableSet_Ioo_real a b

/-- `dyadicReal` is measurable from `ShiftSpace` to `(ℝ, borelMS ℝ)`. -/
lemma measurable_dyadicReal : Measurable dyadicReal := by
  -- Show preimages of `Ioi a` are measurable, hence `Ioo a b = Ioi a ∩ Iio b` are measurable
  have hIoi : ∀ a : ℝ, MeasurableSet (dyadicReal ⁻¹' Set.Ioi a) := by
    intro a
    have heq : dyadicReal ⁻¹' Set.Ioi a =
        ⋃ N : ℕ,
          {b : ℕ → ZMod 2 | a < ∑ ℓ ∈ Finset.range N, ((b ℓ).val : ℝ) * ((2 : ℝ)⁻¹) ^ (ℓ + 1)} := by
      ext b
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_iUnion, Set.mem_ofPred_eq]
      constructor
      · intro h
        have htend := (summable_dyadicTerm b).hasSum.tendsto_sum_nat
        have hev := htend.eventually (isOpen_Ioi.mem_nhds h)
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
        exact ⟨N, hN N le_rfl⟩
      · rintro ⟨N, hN⟩
        exact lt_of_lt_of_le hN ((summable_dyadicTerm b).sum_le_tsum (Finset.range N)
          (fun _ _ => by positivity))
    rw [heq]
    refine MeasurableSet.iUnion fun N => ?_
    -- Depends only on the first `N` coordinates `Fin N` -> finite union of cylinders!
    let S : Set (Fin N → ZMod 2) :=
      {v | a < ∑ ℓ : Fin N, ((v ℓ).val : ℝ) * ((2 : ℝ)⁻¹) ^ (ℓ.val + 1)}
    have hcyl :
      {b : ℕ → ZMod 2 | a < ∑ ℓ ∈ Finset.range N, ((b ℓ).val : ℝ) * ((2 : ℝ)⁻¹) ^ (ℓ + 1)} =
        (fun b : ℕ → ZMod 2 => fun ℓ : Fin N => b ℓ.val) ⁻¹' S := by
      ext b
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, S]
      rw [Fin.sum_univ_eq_sum_range (fun ℓ => ((b ℓ).val : ℝ) * ((2 : ℝ)⁻¹) ^ (ℓ + 1)) N]
    rw [hcyl]
    exact (measurable_pi_iff.mpr fun ℓ => measurable_pi_apply ℓ.val) MeasurableSet.of_discrete
  have hIio : ∀ b : ℝ, MeasurableSet (dyadicReal ⁻¹' Set.Iio b) := by
    intro b
    have heq : dyadicReal ⁻¹' Set.Iio b =
        ⋃ k : ℕ, (dyadicReal ⁻¹' Set.Ioi (b - ((k + 1 : ℕ) : ℝ)⁻¹))ᶜ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion, Set.mem_compl_iff, Set.mem_Ioi,
        not_lt]
      constructor
      · intro hlt
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
        refine ⟨k, ?_⟩
        rw [one_div] at hk
        have : ((k + 1 : ℕ) : ℝ)⁻¹ = ((k : ℝ) + 1)⁻¹ := by norm_cast
        rw [this]; linarith
      · rintro ⟨k, hk⟩
        have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)⁻¹ := by positivity
        linarith
    rw [heq]
    exact MeasurableSet.iUnion fun k => (hIoi _).compl
  change @Measurable ShiftSpace ℝ _ (borelMS ℝ) dyadicReal
  rw [generateFrom_Ioo_real]
  refine measurable_generateFrom ?_
  rintro _ ⟨⟨a, b⟩, rfl⟩
  have heq : dyadicReal ⁻¹' Set.Ioo a b =
    (dyadicReal ⁻¹' Set.Ioi a) ∩ (dyadicReal ⁻¹' Set.Iio b) := by
    ext x; simp [Set.mem_Ioo]
  rw [heq]; exact (hIoi a).inter (hIio b)

/-- Canonical uniform probability measure on `[0, 1]` (Lebesgue measure on `[0, 1]`),
constructed as the pushforward of fair coin flips under `dyadicReal`. -/
noncomputable def unif01 : ProbMeas ℝ :=
  shiftMeasure.map dyadicReal measurable_dyadicReal

/-- Canonical uniform probability measure on `[-1/2, 1/2]`. -/
noncomputable def unifHalf : ProbMeas ℝ :=
  shiftMeasure.map (fun b => dyadicReal b - 1 / 2)
    ((measurable_of_continuous_borel (continuous_id.sub continuous_const)).comp
      measurable_dyadicReal)

/-- Every singleton in `ShiftSpace` is measurable and has `shiftMeasure = 0`. -/
lemma measurableSet_singleton_shift (b : ShiftSpace) : MeasurableSet ({b} : Set ShiftSpace) := by
  have heq : ({b} : Set ShiftSpace) = ⋂ ℓ : ℕ, (fun x : ShiftSpace => x ℓ) ⁻¹' {b ℓ} := by
    ext x; simp [funext_iff]
  rw [heq]
  exact MeasurableSet.iInter fun ℓ => (measurable_pi_apply ℓ) MeasurableSet.of_discrete

lemma uniformFintype_zmod2_singleton (z : ZMod 2) :
    ProbMeas.uniformFintype (ZMod 2) {z} = (2 : ℝ≥0∞)⁻¹ := by
  simp [ProbMeas.uniformFintype, ProbMeas.dirac, ZMod.card, Finset.filter_eq']

lemma shiftMeasure_singleton (b : ShiftSpace) : shiftMeasure {b} = 0 :=
  cantorProb_singleton_eq_zero _ b (fun ℓ => (uniformFintype_zmod2_singleton (b ℓ)).le)
    (measurableSet_singleton_shift b)

lemma unif01_singleton (a : ℝ) : unif01 {a} = 0 := by
  change shiftMeasure (dyadicReal ⁻¹' {a}) = 0
  have hfin := dyadicReal_fiber_finite a
  have heq : dyadicReal ⁻¹' {a} = ⋃ b ∈ hfin.toFinset, ({b} : Set ShiftSpace) := by
    ext b; simp [Set.Finite.mem_toFinset]
  rw [heq]
  apply le_antisymm _ (zero_le)
  calc shiftMeasure (⋃ b ∈ hfin.toFinset, ({b} : Set ShiftSpace))
      ≤ ∑ b ∈ hfin.toFinset, shiftMeasure {b} :=
        shiftMeasure.biUnion_finset_le hfin.toFinset _ fun b _ => measurableSet_singleton_shift b
    _ = 0 := by simp [shiftMeasure_singleton]

/-- MSB-first `n`-bit binary expansion of `k < 2^n`. -/
def msbBit (n k : ℕ) (ℓ : Fin n) : ZMod 2 :=
  if Nat.testBit k (n - 1 - ℓ.val) then 1 else 0

lemma sum_msbBit (n : ℕ) : ∀ k < 2 ^ n,
    ∑ ℓ : Fin n,
      ((msbBit n k ℓ).val : ℝ) * ((2 : ℝ)⁻¹) ^ (ℓ.val + 1) = (k : ℝ) / ((2 ^ n : ℕ) : ℝ) := by
  induction n with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0; simp
  | succ n ih =>
    intro k hk
    have hq_lt : k / 2 < 2 ^ n := by
      have : 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
      omega
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hfirst : ∑ ℓ : Fin n, ((msbBit (n + 1) k ℓ.castSucc).val : ℝ) * ((2 : ℝ)⁻¹) ^ (ℓ.val + 1) =
        ((k / 2 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) := by
      rw [← ih (k / 2) hq_lt]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      have hbit : msbBit (n + 1) k ℓ.castSucc = msbBit n (k / 2) ℓ := by
        unfold msbBit
        simp only [Fin.val_castSucc]
        have hidx : n + 1 - 1 - ℓ.val = (n - 1 - ℓ.val) + 1 := by omega
        simp only [hidx, Nat.testBit_succ]
      rw [hbit]
    have hlast : ((msbBit (n + 1) k (Fin.last n)).val : ℝ) * ((2 : ℝ)⁻¹) ^ (n + 1) =
        ((k % 2 : ℕ) : ℝ) / ((2 ^ (n + 1) : ℕ) : ℝ) := by
      unfold msbBit
      have h0 : n + 1 - 1 - (Fin.last n).val = 0 := by simp
      rw [h0, Nat.testBit_zero]
      by_cases hodd : k % 2 = 1
      · simp [hodd, ZMod.val_one, div_eq_mul_inv]
      · have heven : k % 2 = 0 := by omega
        simp [heven]
    rw [hfirst, hlast]
    have hdiv : (k : ℝ) = 2 * ((k / 2 : ℕ) : ℝ) + ((k % 2 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod k 2).symm
    have hpow : ((2 ^ (n + 1) : ℕ) : ℝ) = 2 * ((2 ^ n : ℕ) : ℝ) := by
      rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat]
    have h2n : ((2 ^ n : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hdiv, hpow]
    field_simp

/-- Prefix-bit value of `b` on its first `n` bits as an integer in `{0, ..., 2^n - 1}`. -/
def prefixNat (n : ℕ) (b : ShiftSpace) : ℕ :=
  ∑ ℓ : Fin n, (b ℓ.val).val * 2 ^ (n - 1 - ℓ.val)

lemma prefixNat_lt (n : ℕ) (b : ShiftSpace) : prefixNat n b < 2 ^ n := by
  induction n with
  | zero => simp [prefixNat]
  | succ n ih =>
    unfold prefixNat
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have h1 : ∑ ℓ : Fin n, (b ℓ.val).val * 2 ^ (n + 1 - 1 - ℓ.val) = 2 * prefixNat n b := by
      unfold prefixNat
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      have hidx : n + 1 - 1 - ℓ.val = (n - 1 - ℓ.val) + 1 := by omega
      rw [hidx, pow_succ]; ring
    have h2 : (b n).val * 2 ^ (n + 1 - 1 - n) ≤ 1 := by
      have hlt := (b n).val_lt
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
      omega
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := pow_succ' 2 n
    omega

lemma prefixNat_sum_real (n : ℕ) (b : ShiftSpace) :
    ∑ ℓ ∈ Finset.range n, ((b ℓ).val : ℝ) * ((2 : ℝ)⁻¹) ^ (ℓ + 1) =
      ((prefixNat n b : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) := by
  rw [← Fin.sum_univ_eq_sum_range]
  unfold prefixNat
  rw [Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 1 - ℓ.val) * (2 : ℝ) ^ (ℓ.val + 1) := by
    rw [← pow_add]; congr 1; omega
  have h2n : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by norm_cast
  rw [h2n, hpow]
  have hnz : (2 : ℝ) ^ (n - 1 - ℓ.val) ≠ 0 := by positivity
  have hnz2 : (2 : ℝ) ^ (ℓ.val + 1) ≠ 0 := by positivity
  rw [mul_inv, ← mul_assoc, mul_assoc (((b ℓ.val).val : ℝ)), mul_inv_cancel₀ hnz, mul_one, inv_pow]

lemma prefixNat_eq_iff (n : ℕ) (b : ShiftSpace) {k : ℕ} (hk : k < 2 ^ n) :
    prefixNat n b = k ↔ ∀ ℓ : Fin n, b ℓ.val = msbBit n k ℓ := by
  constructor
  · intro heq
    induction n generalizing k with
    | zero => intro ℓ; exact Fin.elim0 ℓ
    | succ n ih =>
      have hsplit : prefixNat (n + 1) b = 2 * prefixNat n b + (b n).val := by
        conv_lhs => unfold prefixNat
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        have h1 : ∑ ℓ : Fin n, (b ℓ.val).val * 2 ^ (n + 1 - 1 - ℓ.val) = 2 * prefixNat n b := by
          unfold prefixNat; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          have hidx : n + 1 - 1 - ℓ.val = (n - 1 - ℓ.val) + 1 := by omega
          rw [hidx, pow_succ]; ring
        rw [h1]; simp
      have hbv := (b n).val_lt
      have hdiv : prefixNat n b = k / 2 := by omega
      have hmod : (b n).val = k % 2 := by omega
      have hqlt : k / 2 < 2 ^ n := by have : 2 ^ (n + 1) = 2 * 2 ^ n := pow_succ' 2 n; omega
      have hpre := ih hqlt hdiv
      intro ℓ
      refine Fin.lastCases ?_ (fun i => ?_) ℓ
      · unfold msbBit
        simp only [Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, Nat.testBit_zero]
        by_cases h1 : k % 2 = 1
        · rw [ite_eq_left (by simp [h1])]
          exact ZMod.val_injective 2 (by rw [ZMod.val_one]; omega)
        · rw [ite_eq_right (by simp [h1])]
          exact ZMod.val_injective 2 (by rw [ZMod.val_zero]; omega)
      · have hbit : msbBit (n + 1) k i.castSucc = msbBit n (k / 2) i := by
          unfold msbBit
          simp only [Fin.val_castSucc]
          have hidx : n + 1 - 1 - i.val = (n - 1 - i.val) + 1 := by omega
          simp only [hidx, Nat.testBit_succ]
        rw [hbit]; exact hpre i
  · intro hall
    have hsum : ((prefixNat n b : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) = (k : ℝ) / ((2 ^ n : ℕ) : ℝ) := by
      rw [← prefixNat_sum_real, ← sum_msbBit n k hk, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun ℓ _ => by rw [hall ℓ]
    have h2n : ((2 ^ n : ℕ) : ℝ) ≠ 0 := by positivity
    have hreal : ((prefixNat n b : ℕ) : ℝ) = (k : ℝ) := (div_left_inj₀ h2n).mp hsum
    exact_mod_cast hreal


end SolveAll.QMCConfidenceIntervalsNoEnvelope

end

end Papers.qmc_ci_bounds
