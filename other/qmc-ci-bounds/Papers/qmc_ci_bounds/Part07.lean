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

public import Papers.qmc_ci_bounds.Part06

/-!
# Impossibility of Finite-Sample Valid Randomized Quasi-Monte Carlo Confidence Intervals from
Replicate Means Without Integrand Bounds (Part 7)

Part 7 of 9 of the Lean 4 formalization of Hexagon `2612.01053v1`.
-/

namespace Papers.qmc_ci_bounds

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology Matrix
open Filter Set Function
namespace SolveAll.QMCConfidenceIntervalsNoEnvelope

/-! ### Section 5: Matoušek Linearly Scrambled Digital Nets and Almost-Sure Invertibility of `W` -/

/-! #### General Measurability and Null-Set Helpers -/

lemma measurable_finset_prod_real {α ι : Type*} [MeasurableSpace α] (I : Finset ι)
    (f : ι → α → ℝ) (hm : ∀ i ∈ I, Measurable (f i)) :
    Measurable (fun x => ∏ i ∈ I, f i x) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [measurable_const]
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact measurable_mul_real (hm a (Finset.mem_insert_self a s))
      (ih fun i hi => hm i (Finset.mem_insert_of_mem hi))

lemma measurable_sub_real {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using measurable_add_real hf (measurable_neg_real hg)

lemma measurable_pow_real {α : Type*} [MeasurableSpace α] {f : α → ℝ}
    (hf : Measurable f) (k : ℕ) : Measurable (fun x => (f x) ^ k) :=
  (measurable_of_continuous_borel (continuous_pow k)).comp hf

lemma measurable_matrix_det {α : Type*} [MeasurableSpace α] {n : ℕ}
    (M : α → Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ i j : Fin n, Measurable (fun x => M x i j)) :
    Measurable (fun x => (M x).det) := by
  have heq : (fun x => (M x).det) =
      fun x => ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, M x (σ i) i := by
    ext x; exact Matrix.det_apply' (M x)
  rw [heq]
  exact measurable_finset_sum_real Finset.univ _ fun σ _ =>
    measurable_const_mul_real _ (measurable_finset_prod_real Finset.univ _ fun i _ => hM (σ i) i)

lemma ProbMeas.union_null {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    {A B : Set α} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hA0 : μ A = 0) (hB0 : μ B = 0) : μ (A ∪ B) = 0 := by
  have hsplit : A ∪ B = A ∪ (B \ A) := by ext x; by_cases hx : x ∈ A <;> simp [hx]
  rw [hsplit, μ.union_disjoint hA (hB.diff hA) disjoint_sdiff_self_right, hA0, zero_add]
  exact le_antisymm ((μ.mono (hB.diff hA) hB Set.sdiff_subset).trans_eq hB0) (zero_le)

lemma ProbMeas.iUnion_null {α : Type*} [MeasurableSpace α] (μ : ProbMeas α)
    (f : ℕ → Set α) (hf : ∀ n, MeasurableSet (f n)) (h0 : ∀ n, μ (f n) = 0) :
    μ (⋃ n, f n) = 0 := by
  let g : ℕ → Set α := fun N => ⋃ k ∈ Finset.range N, f k
  have hgm : ∀ N, MeasurableSet (g N) := fun N =>
    MeasurableSet.biUnion (Finset.range N).countable_toSet fun k _ => hf k
  have hgmono : Monotone g := by
    intro a b hab x hx
    simp only [g, Set.mem_iUnion, Finset.mem_range] at hx ⊢
    obtain ⟨k, hk, hxk⟩ := hx
    exact ⟨k, lt_of_lt_of_le hk hab, hxk⟩
  have heq : (⋃ n, f n) = ⋃ N, g N := by
    ext x; simp only [g, Set.mem_iUnion, Finset.mem_range]
    exact ⟨fun ⟨n, hxn⟩ => ⟨n + 1, n, Nat.lt_succ_self n, hxn⟩, fun ⟨_, k, _, hxk⟩ => ⟨k, hxk⟩⟩
  rw [heq, μ.iUnion_eq_iSup_of_monotone g hgm hgmono]
  apply le_antisymm _ (zero_le)
  refine iSup_le fun N => ?_
  calc μ (g N)
      ≤ ∑ k ∈ Finset.range N, μ (f k) := μ.biUnion_finset_le _ _ fun k _ => hf k
    _ = ∑ _k ∈ Finset.range N, (0 : ℝ≥0∞) := Finset.sum_congr rfl fun k _ => h0 k
    _ = 0 := by simp

lemma finPiProb_coord_null : ∀ {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, ProbMeas (X i)) (j : Fin n) {A : Set (X j)} (_hA : MeasurableSet A),
    μ j A = 0 → finPiProb μ ((fun x : ∀ i, X i => x j) ⁻¹' A) = 0
  | 0, _, _, _, j, _, _, _ => Fin.elim0 j
  | m + 1, X, _, μ, j, A, hA, h0 => by
      rw [finPiProb_piFinSuccAbove μ j ((measurable_pi_apply j) hA)]
      change prodProb (μ j) (finPiProb fun k : Fin m => μ (j.succAbove k))
        ((MeasurableEquiv.piFinSuccAbove X j).symm ⁻¹' ((fun x => x j) ⁻¹' A)) = 0
      have hpre : (MeasurableEquiv.piFinSuccAbove X j).symm ⁻¹' ((fun x => x j) ⁻¹' A) =
          A ×ˢ Set.univ := by
        ext ⟨xj, xs⟩
        simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
      rw [hpre, prodProb_prod (μ j) _ hA MeasurableSet.univ, h0, zero_mul]

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

/-! #### Matoušek Linearly Scrambled Digital Nets (`E = ∞`) -/

/-- Strictly lower-triangular binary scrambling matrix space `∏_{ℓ=0}^∞ (Fin ℓ → 𝔽_2)`
    (diagonal entries are fixed to `1`, matching Matoušek 1998 linear scrambling). -/
abbrev LowerTriSpace : Type := ∀ ℓ : ℕ, Fin ℓ → ZMod 2

/-- Single-coordinate linear scramble and digital shift `(L, D)`. -/
abbrev CoordScrambleSpace : Type := LowerTriSpace × ShiftSpace

/-- Full `s`-dimensional linearly scrambled digital net randomization `ω : Fin s → (L_b, D_b)`. -/
abbrev NetSpace (s : ℕ) : Type := Fin s → CoordScrambleSpace

/-- `r` independent replicates of an `s`-dimensional linearly scrambled digital net. -/
abbrev ReplicateSpace (s r : ℕ) : Type := Fin r → NetSpace s

/-- Uniform product probability measure on lower-triangular scrambling matrices `L`. -/
noncomputable def lowerTriMeasure : ProbMeas LowerTriSpace :=
  cantorProb fun ℓ : ℕ => ProbMeas.uniformFintype (Fin ℓ → ZMod 2)

/-- Product probability measure on a single coordinate scramble `(L, D)`. -/
noncomputable def coordScrambleMeasure : ProbMeas CoordScrambleSpace :=
  prodProb lowerTriMeasure shiftMeasure

/-- Product probability measure on `NetSpace s`. -/
noncomputable def netMeasure (s : ℕ) : ProbMeas (NetSpace s) :=
  finPiProb fun _ : Fin s => coordScrambleMeasure

/-- Product probability measure on `r` independent replicates `ReplicateSpace s r`. -/
noncomputable def replicateMeasure (s r : ℕ) : ProbMeas (ReplicateSpace s r) :=
  finPiProb fun _ : Fin r => netMeasure s

/-- `c`-th binary digit of point index `i ∈ {0, ..., 2^M - 1}`. -/
def indexBit (M : ℕ) (i : Fin (2 ^ M)) (c : Fin M) : ZMod 2 :=
  if i.val.testBit c.val then 1 else 0

/-- Row `ℓ`, column `c` of the Matoušek linearly scrambled generator matrix `(I + L) C₀`. -/
def scrambledGenMatrix {M : ℕ} (C₀ : ℕ → Fin M → ZMod 2) (L : LowerTriSpace)
    (ℓ : ℕ) (c : Fin M) : ZMod 2 :=
  C₀ ℓ c + ∑ k : Fin ℓ, L ℓ k * C₀ k.val c

/-- `ℓ`-th binary digit of the `i`-th point in a single linearly scrambled coordinate. -/
def scrambledBit {M : ℕ} (C₀ : ℕ → Fin M → ZMod 2) (ω : CoordScrambleSpace)
    (i : Fin (2 ^ M)) (ℓ : ℕ) : ZMod 2 :=
  (∑ c : Fin M, scrambledGenMatrix C₀ ω.1 ℓ c * indexBit M i c) + ω.2 ℓ

/-- `i`-th point in `[0, 1]^s` of the linearly scrambled digital net with generator matrices `C`. -/
noncomputable def netPoint {s M : ℕ} (C : Fin s → ℕ → Fin M → ZMod 2)
    (ω : NetSpace s) (i : Fin (2 ^ M)) (b : Fin s) : ℝ :=
  dyadicReal (scrambledBit (C b) (ω b) i)

/-- Single-replicate RQMC sample mean `μ̂_m(f) = 2^{-M} ∑_{i=0}^{2^M - 1} f(x_i)`. -/
noncomputable def rqmcMean {s M : ℕ} (C : Fin s → ℕ → Fin M → ZMod 2)
    (f : (Fin s → ℝ) → ℝ) (ω : NetSpace s) : ℝ :=
  ((2 ^ M : ℕ) : ℝ)⁻¹ * ∑ i : Fin (2 ^ M), f (netPoint C ω i)

/-- Vector of `r` independent RQMC replicate means `(μ̂_{m,1}, ..., μ̂_{m,r})`. -/
noncomputable def rqmcEstimatorVec {s M r : ℕ} (C : Fin s → ℕ → Fin M → ZMod 2)
    (f : (Fin s → ℝ) → ℝ) (Ω : ReplicateSpace s r) (j : Fin r) : ℝ :=
  rqmcMean C f (Ω j)

lemma netPoint_mem_unitCube {s M : ℕ} (C : Fin s → ℕ → Fin M → ZMod 2)
    (ω : NetSpace s) (i : Fin (2 ^ M)) :
    netPoint C ω i ∈ unitCube s := by
  intro b _
  exact ⟨dyadicReal_nonneg _, dyadicReal_le_one _⟩

open Classical in
lemma measurable_scrambledBit {M : ℕ} (C₀ : ℕ → Fin M → ZMod 2) (i : Fin (2 ^ M)) :
    Measurable (fun ω : CoordScrambleSpace => scrambledBit C₀ ω i) := by
  refine measurable_pi_iff.mpr fun ℓ => ?_
  intro E _
  have hpre : (fun ω : CoordScrambleSpace => scrambledBit C₀ ω i ℓ) ⁻¹' E =
      (fun ω : CoordScrambleSpace => (ω.1 ℓ, ω.2 ℓ)) ⁻¹'
        {p : (Fin ℓ → ZMod 2) × ZMod 2 |
          ((∑ c : Fin M, (C₀ ℓ c + ∑ k : Fin ℓ, p.1 k * C₀ k.val c) * indexBit M i c) + p.2) ∈ E} :=
            rfl
  rw [hpre]
  have hpair : Measurable (fun ω : CoordScrambleSpace => (ω.1 ℓ, ω.2 ℓ)) :=
    ((measurable_pi_apply ℓ).comp measurable_fst).prodMk
      ((measurable_pi_apply ℓ).comp measurable_snd)
  refine hpair ?_
  set S : Set ((Fin ℓ → ZMod 2) × ZMod 2) :=
    {p | ((∑ c : Fin M, (C₀ ℓ c + ∑ k : Fin ℓ, p.1 k * C₀ k.val c) * indexBit M i c) + p.2) ∈ E}
  have hS : S = ⋃ p ∈ (Finset.univ : Finset ((Fin ℓ → ZMod 2) × ZMod 2)).filter (· ∈ S),
      ({p.1} : Set (Fin ℓ → ZMod 2)) ×ˢ ({p.2} : Set (ZMod 2)) := by
    ext ⟨u, v⟩; simp
  rw [hS]
  exact MeasurableSet.biUnion (Finset.countable_toSet _) fun p _ =>
    MeasurableSet.of_discrete.prod MeasurableSet.of_discrete

lemma measurable_netPoint {s M : ℕ} (C : Fin s → ℕ → Fin M → ZMod 2) (i : Fin (2 ^ M)) :
    Measurable (fun ω : NetSpace s => netPoint C ω i) :=
  measurable_pi_iff.mpr fun b =>
    measurable_dyadicReal.comp ((measurable_scrambledBit (C b) i).comp (measurable_pi_apply b))

lemma measurable_rqmcMean {s M : ℕ} (C : Fin s → ℕ → Fin M → ZMod 2)
    {f : (Fin s → ℝ) → ℝ} (hf : Measurable f) :
    Measurable (rqmcMean C f) :=
  measurable_const_mul_real _ (measurable_finset_sum_real Finset.univ _ fun i _ =>
    hf.comp (measurable_netPoint C i))

lemma measurable_rqmcEstimatorVec {s M r : ℕ} (C : Fin s → ℕ → Fin M → ZMod 2)
    {f : (Fin s → ℝ) → ℝ} (hf : Measurable f) :
    Measurable (rqmcEstimatorVec C f (r := r)) :=
  measurable_pi_iff.mpr fun j => (measurable_rqmcMean C hf).comp (measurable_pi_apply j)

/-- Almost surely, every point of every replicate has coordinate `0` strictly less than `1`. -/
lemma netPoint_lt_one_ae {s M r : ℕ} (hs : 1 ≤ s) (C : Fin s → ℕ → Fin M → ZMod 2) :
    replicateMeasure s r
      {Ω : ReplicateSpace s r | ∃ j : Fin r, ∃ i : Fin (2 ^ M), netPoint C (Ω j) i ⟨0, hs⟩ = 1} =
        0 := by
  let b₀ : Fin s := ⟨0, hs⟩
  have hcoord : ∀ i : Fin (2 ^ M),
      coordScrambleMeasure {ω₀ : CoordScrambleSpace | dyadicReal (scrambledBit (C b₀) ω₀ i) = 1} =
        0 := by
    intro i
    change probExpect lowerTriMeasure
      (fun L => shiftMeasure {D : ShiftSpace | dyadicReal (scrambledBit (C b₀) (L, D) i) = 1}) = 0
    have hslice : ∀ L : LowerTriSpace,
        shiftMeasure {D : ShiftSpace | dyadicReal (scrambledBit (C b₀) (L, D) i) = 1} = 0 := by
      intro L
      let d₀ : ShiftSpace :=
        fun ℓ => 1 + ∑ c : Fin M, scrambledGenMatrix (C b₀) L ℓ c * indexBit M i c
      have hsing : {D : ShiftSpace | dyadicReal (scrambledBit (C b₀) (L, D) i) = 1} = {d₀} := by
        ext D
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, dyadicReal_eq_one_iff, funext_iff,
          scrambledBit, d₀]
        constructor
        · intro h ℓ
          have hℓ := h ℓ
          have := congrArg (fun z : ZMod 2 =>
            z + ∑ c : Fin M, scrambledGenMatrix (C b₀) L ℓ c * indexBit M i c) hℓ
          rw [add_right_comm, zmod2_add_self, zero_add] at this
          exact this
        · intro h ℓ
          rw [h ℓ, ← add_assoc, add_comm _ (1 : ZMod 2), add_assoc, zmod2_add_self, add_zero]
      rw [hsing]
      exact shiftMeasure_singleton d₀
    simp_rw [hslice]
    exact probExpect_const lowerTriMeasure 0 (zero_le)
  have hji : ∀ (j : Fin r) (i : Fin (2 ^ M)),
      replicateMeasure s r {Ω : ReplicateSpace s r | netPoint C (Ω j) i b₀ = 1} = 0 := by
    intro j i
    have hnet : netMeasure s {ω : NetSpace s | netPoint C ω i b₀ = 1} = 0 := by
      have hm :
        MeasurableSet {ω₀ : CoordScrambleSpace | dyadicReal (scrambledBit (C b₀) ω₀ i) = 1} :=
        (measurable_dyadicReal.comp (measurable_scrambledBit (C b₀) i))
          (measurableSet_singleton_real 1)
      exact finPiProb_coord_null (fun _ : Fin s => coordScrambleMeasure) b₀ hm (hcoord i)
    have hmn : MeasurableSet {ω : NetSpace s | netPoint C ω i b₀ = 1} :=
      ((measurable_pi_apply b₀).comp (measurable_netPoint C i)) (measurableSet_singleton_real 1)
    exact finPiProb_coord_null (fun _ : Fin r => netMeasure s) j hmn hnet
  have hunion :
    {Ω : ReplicateSpace s r | ∃ j : Fin r, ∃ i : Fin (2 ^ M), netPoint C (Ω j) i b₀ = 1} =
      ⋃ p ∈ (Finset.univ : Finset (Fin r × Fin (2 ^ M))),
        {Ω : ReplicateSpace s r | netPoint C (Ω p.1) p.2 b₀ = 1} := by
    ext Ω; simp [Prod.exists]
  rw [hunion]
  apply le_antisymm _ (zero_le)
  calc replicateMeasure s r (⋃ p ∈ (Finset.univ : Finset (Fin r × Fin (2 ^ M))),
          {Ω : ReplicateSpace s r | netPoint C (Ω p.1) p.2 b₀ = 1})
      ≤ ∑ p ∈ (Finset.univ : Finset (Fin r × Fin (2 ^ M))),
          replicateMeasure s r {Ω : ReplicateSpace s r | netPoint C (Ω p.1) p.2 b₀ = 1} :=
        (replicateMeasure s r).biUnion_finset_le _ _ fun p _ =>
          (((measurable_pi_apply b₀).comp (measurable_netPoint C p.2)).comp
            (measurable_pi_apply p.1))
            (measurableSet_singleton_real 1)
    _ = ∑ _p ∈ (Finset.univ : Finset (Fin r × Fin (2 ^ M))), (0 : ℝ≥0∞) :=
        Finset.sum_congr rfl fun p _ => hji p.1 p.2
    _ = 0 := by simp

/-! #### Almost-Sure Infinite Zero-Rows of the Linearly Scrambled Generator Matrix -/

/-- Set of row indices `ℓ` where row `ℓ` of `(I + L) C₀` is identically zero. -/
def zeroRows {M : ℕ} (C₀ : ℕ → Fin M → ZMod 2) (L : LowerTriSpace) : Set ℕ :=
  {ℓ : ℕ | ∀ c : Fin M, scrambledGenMatrix C₀ L ℓ c = 0}

lemma measurableSet_zeroRows_finite {M : ℕ} (C₀ : ℕ → Fin M → ZMod 2) :
    MeasurableSet {L : LowerTriSpace | (zeroRows C₀ L).Finite} := by
  let badRow : ∀ ℓ : ℕ, Set (Fin ℓ → ZMod 2) := fun ℓ =>
    {u | ∃ c : Fin M, C₀ ℓ c + ∑ k : Fin ℓ, u k * C₀ k.val c ≠ 0}
  have heq : {L : LowerTriSpace | (zeroRows C₀ L).Finite} =
      ⋃ K : ℕ, ⋂ m : ℕ, (fun L : LowerTriSpace => L (K + m)) ⁻¹' badRow (K + m) := by
    ext L
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage, badRow,
      zeroRows, scrambledGenMatrix]
    constructor
    · intro hfin
      obtain ⟨K, hK⟩ := hfin.bddAbove
      refine ⟨K + 1, fun m => ?_⟩
      by_contra h
      push Not at h
      have hmem : K + 1 +
        m ∈ {ℓ : ℕ | ∀ c : Fin M, C₀ ℓ c + ∑ k : Fin ℓ, L ℓ k * C₀ k.val c = 0} := h
      have hle := hK hmem
      omega
    · rintro ⟨K, hK⟩
      refine (Set.finite_lt_nat K).subset fun ℓ hℓ => ?_
      by_contra hge
      have hge' : K ≤ ℓ := not_lt.mp hge
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hge'
      obtain ⟨c, hc⟩ := hK m
      exact hc (hℓ c)
  rw [heq]
  exact MeasurableSet.iUnion fun K => MeasurableSet.iInter fun m =>
    (measurable_pi_apply (K + m)) MeasurableSet.of_discrete

open Classical in
/-- Almost surely under `lowerTriMeasure`, infinitely many rows of `(I + L) C₀` are zero. -/
lemma zeroRows_infinite_ae {M : ℕ} (C₀ : ℕ → Fin M → ZMod 2) :
    lowerTriMeasure {L : LowerTriSpace | (zeroRows C₀ L).Finite} = 0 := by
  let badRow : ∀ ℓ : ℕ, Set (Fin ℓ → ZMod 2) := fun ℓ =>
    {u | ∃ c : Fin M, C₀ ℓ c + ∑ k : Fin ℓ, u k * C₀ k.val c ≠ 0}
  let noZeroFrom : ℕ → Set LowerTriSpace := fun K =>
    ⋂ m : ℕ, (fun L : LowerTriSpace => L (K + m)) ⁻¹' badRow (K + m)
  -- Since `Fin M → ZMod 2` is finite, after some threshold `ℓ₀` every row `C₀ ℓ` repeats an
  -- earlier row
  let R : Finset (Fin M → ZMod 2) :=
    (Finset.univ : Finset (Fin M → ZMod 2)).filter fun v => ∃ k : ℕ, C₀ k = v
  let ℓ₀ : ℕ := (R.sup fun v => if h : ∃ k : ℕ, C₀ k = v then h.choose else 0) + 1
  have hrep : ∀ ℓ : ℕ, ℓ₀ ≤ ℓ → ∃ k : Fin ℓ, C₀ k.val = C₀ ℓ := by
    intro ℓ hℓ
    have hv : ∃ k : ℕ, C₀ k = C₀ ℓ := ⟨ℓ, rfl⟩
    have hmem : C₀ ℓ ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
    have hle : (if h : ∃ k : ℕ, C₀ k = C₀ ℓ then h.choose else 0) ≤
        R.sup (fun v => if h : ∃ k : ℕ, C₀ k = v then h.choose else 0) :=
      Finset.le_sup (f := fun v => if h : ∃ k : ℕ, C₀ k = v then h.choose else 0) hmem
    rw [dite_eq_left hv] at hle
    exact ⟨⟨hv.choose, by omega⟩, hv.choose_spec⟩
  -- For every `ℓ ≥ ℓ₀`, `uniformFintype (badRow ℓ) ≤ 1 - (2^M)⁻¹`
  let q : ℝ≥0∞ := 1 - ((2 ^ M : ℕ) : ℝ≥0∞)⁻¹
  have hq_lt1 : q < 1 :=
    ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero
      (ENNReal.inv_ne_zero.mpr (ennreal_two_pow_ne_top M))
  have hrow_le : ∀ ℓ : ℕ, ℓ₀ ≤ ℓ →
      ProbMeas.uniformFintype (Fin ℓ → ZMod 2) (badRow ℓ) ≤ q := by
    intro ℓ hℓ
    obtain ⟨k₀, hk₀⟩ := hrep ℓ hℓ
    let T : (Fin ℓ → ZMod 2) → (Fin M → ZMod 2) := fun u c => ∑ k : Fin ℓ, u k * C₀ k.val c
    have hT_add : ∀ u v : Fin ℓ → ZMod 2, T (u + v) = T u + T v := by
      intro u v; ext c; simp only [T, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    let u₀ : Fin ℓ → ZMod 2 := Pi.single k₀ 1
    have hTu₀ : T u₀ = C₀ ℓ := by
      ext c; simp only [T, u₀]
      rw [Finset.sum_eq_single k₀]
      · simp [hk₀]
      · intro k _ hkne; simp [Pi.single_eq_of_ne hkne]
      · intro h; exact (h (Finset.mem_univ k₀)).elim
    let Ker : Finset (Fin ℓ → ZMod 2) := Finset.univ.filter fun u => T u = 0
    let Sol : Finset (Fin ℓ → ZMod 2) := Finset.univ.filter fun u => u ∈ (badRow ℓ)ᶜ
    have hker_le_sol : Ker.card ≤ Sol.card := by
      have hinj : Set.InjOn (fun u : Fin ℓ → ZMod 2 => u + u₀) Ker := by
        intro u₁ _ u₂ _ heq
        have := congrArg (· + u₀) heq
        ext k
        have hk := congr_fun this k
        simp only [Pi.add_apply] at hk
        rw [add_assoc, zmod2_add_self, add_zero, add_assoc, zmod2_add_self, add_zero] at hk
        exact hk
      have hmaps : Set.MapsTo (fun u : Fin ℓ → ZMod 2 => u + u₀) Ker Sol := by
        intro u hu
        have hTu : T u = 0 := (Finset.mem_filter.mp hu).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [Set.mem_compl_iff, badRow, Set.mem_ofPred_eq, not_exists, not_not]
        intro c
        have hc := congr_fun (by rw [hT_add, hTu, zero_add, hTu₀] : T (u + u₀) = C₀ ℓ) c
        change C₀ ℓ c + T (u + u₀) c = 0
        rw [hc, zmod2_add_self]
      exact Finset.card_le_card_of_injOn (fun u => u + u₀) hmaps hinj
    -- Pigeonhole over `v : Fin M → ZMod 2`: every nonempty fiber `T⁻¹(v)` has size `≤ Ker.card`
    have hcard_all : Fintype.card (Fin ℓ → ZMod 2) ≤ Fintype.card (Fin M → ZMod 2) * Ker.card := by
      have hpart : Fintype.card (Fin ℓ → ZMod 2) =
          ∑ v : Fin M → ZMod 2, (Finset.univ.filter fun u : Fin ℓ → ZMod 2 => T u = v).card := by
        rw [← Finset.card_univ, ← Finset.card_biUnion]
        · congr 1; ext u; simp
        · intro v₁ _ v₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro u h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hpart]
      calc ∑ v : Fin M → ZMod 2, (Finset.univ.filter fun u : Fin ℓ → ZMod 2 => T u = v).card
          ≤ ∑ _v : Fin M → ZMod 2, Ker.card := by
            refine Finset.sum_le_sum fun v _ => ?_
            by_cases hne : (Finset.univ.filter fun u : Fin ℓ → ZMod 2 => T u = v).Nonempty
            · obtain ⟨w, hw⟩ := hne
              have hTw : T w = v := (Finset.mem_filter.mp hw).2
              refine Finset.card_le_card_of_injOn (fun u => u + w) ?_ ?_
              · intro u hu
                have hTu : T u = v := (Finset.mem_filter.mp hu).2
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                rw [hT_add, hTu, hTw]
                ext c; exact zmod2_add_self _
              · intro u₁ _ u₂ _ heq
                have := congrArg (· + w) heq
                ext k
                have hk := congr_fun this k
                simp only [Pi.add_apply] at hk
                rw [add_assoc, zmod2_add_self, add_zero, add_assoc, zmod2_add_self, add_zero] at hk
                exact hk
            · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
        _ = Fintype.card (Fin M → ZMod 2) * Ker.card := by simp
    have hcard_sol : Fintype.card (Fin ℓ → ZMod 2) ≤ 2 ^ M * Sol.card := by
      have hMcard : Fintype.card (Fin M → ZMod 2) = 2 ^ M := by simp [ZMod.card]
      calc Fintype.card (Fin ℓ → ZMod 2)
          ≤ Fintype.card (Fin M → ZMod 2) * Ker.card := hcard_all
        _ = 2 ^ M * Ker.card := by rw [hMcard]
        _ ≤ 2 ^ M * Sol.card := Nat.mul_le_mul_left _ hker_le_sol
    have hcompl_ge : ((2 ^ M : ℕ) : ℝ≥0∞)⁻¹ ≤
      ProbMeas.uniformFintype (Fin ℓ → ZMod 2) (badRow ℓ)ᶜ := by
      have heval : ProbMeas.uniformFintype (Fin ℓ → ZMod 2) (badRow ℓ)ᶜ =
          (Fintype.card (Fin ℓ → ZMod 2) : ℝ≥0∞)⁻¹ * (Sol.card : ℝ≥0∞) := by
        change (Fintype.card (Fin ℓ → ZMod 2) : ℝ≥0∞)⁻¹ *
          ∑ u : Fin ℓ → ZMod 2, (ProbMeas.dirac u) (badRow ℓ)ᶜ = _
        congr 1
        have hsum : (∑ u : Fin ℓ → ZMod 2, (ProbMeas.dirac u) (badRow ℓ)ᶜ) =
            ∑ _u ∈ Sol, (1 : ℝ≥0∞) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases hu : u ∈ (badRow ℓ)ᶜ <;> simp [ProbMeas.dirac, hu]
        rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [heval]
      have hcard_pos : (Fintype.card (Fin ℓ → ZMod 2) : ℝ≥0∞) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hcard_top : (Fintype.card (Fin ℓ → ZMod 2) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      have hcast : (Fintype.card (Fin ℓ → ZMod 2) : ℝ≥0∞) ≤
        ((2 ^ M : ℕ) : ℝ≥0∞) * (Sol.card : ℝ≥0∞) := by
        exact_mod_cast hcard_sol
      calc ((2 ^ M : ℕ) : ℝ≥0∞)⁻¹
          = (Fintype.card (Fin ℓ → ZMod 2) : ℝ≥0∞)⁻¹ *
              (Fintype.card (Fin ℓ → ZMod 2) : ℝ≥0∞) * ((2 ^ M : ℕ) : ℝ≥0∞)⁻¹ := by
            rw [ENNReal.inv_mul_cancel hcard_pos hcard_top, one_mul]
        _ ≤ (Fintype.card (Fin ℓ → ZMod 2) : ℝ≥0∞)⁻¹ *
              (((2 ^ M : ℕ) : ℝ≥0∞) * (Sol.card : ℝ≥0∞)) * ((2 ^ M : ℕ) : ℝ≥0∞)⁻¹ := by gcongr
        _ = (Fintype.card (Fin ℓ → ZMod 2) : ℝ≥0∞)⁻¹ * (Sol.card : ℝ≥0∞) *
              (((2 ^ M : ℕ) : ℝ≥0∞) * ((2 ^ M : ℕ) : ℝ≥0∞)⁻¹) := by ring
        _ = (Fintype.card (Fin ℓ → ZMod 2) : ℝ≥0∞)⁻¹ * (Sol.card : ℝ≥0∞) := by
            rw [ENNReal.mul_inv_cancel (ennreal_two_pow_ne_zero M) (ennreal_two_pow_ne_top M),
              mul_one]
    have hcompl_eq : ProbMeas.uniformFintype (Fin ℓ → ZMod 2) (badRow ℓ) =
        1 - ProbMeas.uniformFintype (Fin ℓ → ZMod 2) (badRow ℓ)ᶜ := by
      have h1 :=
        (ProbMeas.uniformFintype (Fin ℓ → ZMod 2)).compl_eq (s :=
        (badRow ℓ)ᶜ) MeasurableSet.of_discrete
      simpa using h1
    rw [hcompl_eq]
    exact tsub_le_tsub_left hcompl_ge 1
  -- Show `lowerTriMeasure (noZeroFrom K) = 0` for every `K`
  have hno_null : ∀ K : ℕ, lowerTriMeasure (noZeroFrom K) = 0 := by
    intro K
    let K' := max K ℓ₀
    refine ENNReal.eq_zero_of_le_mul_pow (ε := (1 : ℝ≥0)) hq_lt1 fun n => ?_
    rw [ENNReal.coe_one, one_mul]
    have hsub : noZeroFrom K ⊆ ((Finset.Ico K' (K' + n) : Finset ℕ) : Set ℕ).pi badRow := by
      intro L hL ℓ hℓ
      rw [Finset.mem_coe, Finset.mem_Ico] at hℓ
      have hK_le : K ≤ ℓ := (le_max_left K ℓ₀).trans hℓ.1
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hK_le
      exact Set.mem_iInter.mp hL m
    have hm1 : MeasurableSet (noZeroFrom K) :=
      MeasurableSet.iInter fun m => (measurable_pi_apply (K + m)) MeasurableSet.of_discrete
    have hm2 : MeasurableSet (((Finset.Ico K' (K' + n) : Finset ℕ) : Set ℕ).pi badRow) :=
      MeasurableSet.pi (Finset.countable_toSet _) fun _ _ => MeasurableSet.of_discrete
    calc lowerTriMeasure (noZeroFrom K)
        ≤ lowerTriMeasure (((Finset.Ico K' (K' + n) : Finset ℕ) : Set ℕ).pi badRow) :=
          lowerTriMeasure.mono hm1 hm2 hsub
      _ = ∏ ℓ ∈ Finset.Ico K' (K' + n), ProbMeas.uniformFintype (Fin ℓ → ZMod 2) (badRow ℓ) :=
          cantorProb_pi _ _ _
      _ ≤ ∏ _ℓ ∈ Finset.Ico K' (K' + n), q := Finset.prod_le_prod fun ℓ hℓ =>
          hrow_le ℓ ((le_max_right K ℓ₀).trans (Finset.mem_Ico.mp hℓ).1)
      _ = q ^ n := by rw [Finset.prod_const, Nat.card_Ico, Nat.add_sub_cancel_left]
  have heq : {L : LowerTriSpace | (zeroRows C₀ L).Finite} = ⋃ K : ℕ, noZeroFrom K := by
    ext L
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage, noZeroFrom,
      badRow, zeroRows, scrambledGenMatrix]
    constructor
    · intro hfin
      obtain ⟨K, hK⟩ := hfin.bddAbove
      refine ⟨K + 1, fun m => ?_⟩
      by_contra h
      push Not at h
      have hmem : K + 1 +
        m ∈ {ℓ : ℕ | ∀ c : Fin M, C₀ ℓ c + ∑ k : Fin ℓ, L ℓ k * C₀ k.val c = 0} := h
      have hle := hK hmem
      omega
    · rintro ⟨K, hK⟩
      refine (Set.finite_lt_nat K).subset fun ℓ hℓ => ?_
      by_contra hge
      have hge' : K ≤ ℓ := not_lt.mp hge
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hge'
      obtain ⟨c, hc⟩ := hK m
      exact hc (hℓ c)
  rw [heq]
  exact lowerTriMeasure.iUnion_null noZeroFrom
    (fun K => MeasurableSet.iInter fun m => (measurable_pi_apply (K + m)) MeasurableSet.of_discrete)
    hno_null

/-! #### Finite Root Set of Nonzero Real Polynomials -/

lemma poly_roots_finite : ∀ (d : ℕ) (a : Fin (d + 1) → ℝ),
    a (Fin.last d) ≠ 0 →
    {u : ℝ | ∑ k : Fin (d + 1), a k * u ^ k.val = 0}.Finite
  | 0, a, ha => by
      have hempty : {u : ℝ | ∑ k : Fin 1, a k * u ^ k.val = 0} = ∅ := by
        ext u
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, Fin.sum_univ_one,
          Fin.val_zero, pow_zero, mul_one]
        exact ha
      rw [hempty]; exact Set.finite_empty
  | d + 1, a, ha => by
      by_cases hne : {u : ℝ | ∑ k : Fin (d + 2), a k * u ^ k.val = 0}.Nonempty
      · obtain ⟨r₀, hr₀⟩ := hne
        have hr0 : ∑ k : Fin (d + 2), a k * r₀ ^ k.val = 0 := hr₀
        let b : Fin (d + 1) → ℝ := fun j =>
          ∑ k : Fin (d + 1), if j.val ≤ k.val then a k.succ * r₀ ^ (k.val - j.val) else 0
        have hb_last : b (Fin.last d) = a (Fin.last (d + 1)) := by
          dsimp only [b]
          rw [Finset.sum_eq_single (Fin.last d)]
          · simp [Fin.succ_last]
          · intro k _ hkne
            have hlt : k.val < d :=
              lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) (fun h => hkne (Fin.ext h))
            simp [not_le.mpr hlt]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have hfac : ∀ u : ℝ,
            ∑ k : Fin (d + 2), a k * u ^ k.val =
              (u - r₀) * ∑ j : Fin (d + 1), b j * u ^ j.val := by
          intro u
          have hsub : ∑ k : Fin (d + 2), a k * u ^ k.val =
              ∑ k : Fin (d + 1), a k.succ * (u ^ (k.val + 1) - r₀ ^ (k.val + 1)) := by
            calc ∑ k : Fin (d + 2), a k * u ^ k.val
                = (∑ k : Fin (d + 2), a k * u ^ k.val) - (∑ k : Fin (d + 2), a k * r₀ ^ k.val) := by
                  rw [hr0, sub_zero]
              _ = ∑ k : Fin (d + 2), a k * (u ^ k.val - r₀ ^ k.val) := by
                  rw [← Finset.sum_sub_distrib]
                  refine Finset.sum_congr rfl fun k _ => by ring
              _ = a 0 * (u ^ 0 - r₀ ^ 0) +
                    ∑ k : Fin (d + 1), a k.succ * (u ^ (k.val + 1) - r₀ ^ (k.val + 1)) :=
                  Fin.sum_univ_succ _
              _ = ∑ k : Fin (d + 1), a k.succ * (u ^ (k.val + 1) - r₀ ^ (k.val + 1)) := by simp
          rw [hsub]
          have hgeom_k : ∀ k : Fin (d + 1),
              a k.succ * (u ^ (k.val + 1) - r₀ ^ (k.val + 1)) =
              (u - r₀) * ∑ j : Fin (d + 1),
                if j.val ≤ k.val then a k.succ * r₀ ^ (k.val - j.val) * u ^ j.val else 0 := by
            intro k
            have hg := geom_sum₂_mul u r₀ (k.val + 1)
            have hg' : u ^ (k.val + 1) - r₀ ^ (k.val + 1) =
                (u - r₀) * ∑ i ∈ Finset.range (k.val + 1), u ^ i * r₀ ^ (k.val - i) := by
              rw [← hg, mul_comm]; congr 1
            rw [hg']
            have hsum_eq : ∑ j : Fin (d + 1),
                (if j.val ≤ k.val then a k.succ * r₀ ^ (k.val - j.val) * u ^ j.val else 0) =
                a k.succ * ∑ i ∈ Finset.range (k.val + 1), u ^ i * r₀ ^ (k.val - i) := by
              rw [Finset.mul_sum, ← Finset.sum_filter]
              refine Finset.sum_bij (fun j _ => j.val)
                (fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2))
                (fun _ _ _ _ h => Fin.ext h)
                (fun i hi =>
                  ⟨⟨i, lt_of_lt_of_le (Finset.mem_range.mp hi) (Nat.succ_le_of_lt k.isLt)⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)⟩, rfl⟩)
                (fun j _ => by ring)
            rw [hsum_eq]; ring
          simp_rw [hgeom_k, ← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [b]; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
        have hsub_roots : {u : ℝ | ∑ k : Fin (d + 2), a k * u ^ k.val = 0} ⊆
            ({r₀} : Set ℝ) ∪ {u : ℝ | ∑ j : Fin (d + 1), b j * u ^ j.val = 0} := by
          intro u hu
          rw [Set.mem_ofPred_eq, hfac u, mul_eq_zero] at hu
          rcases hu with h1 | h2
          · exact Or.inl (sub_eq_zero.mp h1)
          · exact Or.inr h2
        exact ((Set.finite_singleton r₀).union
          (poly_roots_finite d b (hb_last ▸ ha))).subset hsub_roots
      · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Set.finite_empty

/-! #### Carry-Free Decoupling, Hyperplane Null Lemma, and Almost-Sure Invertibility of `W` -/

/-- `k`-th centered factorial monomial RQMC discrepancy `((k+1)!)⁻¹ (μ̂_m(x_0^{k+1}) - 1/(k+2))`. -/
noncomputable def wRow {s M : ℕ} (hs : 1 ≤ s) (C : Fin s → ℕ → Fin M → ZMod 2)
    (ω : NetSpace s) (k : ℕ) : ℝ :=
  ((k + 1).factorial : ℝ)⁻¹ *
    (rqmcMean C (fun x => (x ⟨0, hs⟩) ^ (k + 1)) ω - 1 / ((k + 2 : ℕ) : ℝ))

/-- `r × r` random polynomial-moment response matrix `W_{j, k} = wRow (Ω j) k`. -/
noncomputable def wMat {s M r : ℕ} (hs : 1 ≤ s) (C : Fin s → ℕ → Fin M → ZMod 2)
    (Ω : ReplicateSpace s r) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun j k => wRow hs C (Ω j) k.val

lemma measurable_W_row {s M : ℕ} (hs : 1 ≤ s) (C : Fin s → ℕ → Fin M → ZMod 2) (k : ℕ) :
    Measurable (fun ω : NetSpace s => wRow hs C ω k) :=
  measurable_const_mul_real _ (measurable_sub_real
    (measurable_rqmcMean C (measurable_pow_real (measurable_pi_apply (⟨0, hs⟩ : Fin s)) (k + 1)))
    measurable_const)

open Classical in
/-- Any fixed nontrivial linear combination of `wRow` entries vanishes with probability `0`. -/
lemma hyperplane_null {s M r : ℕ} (hs : 1 ≤ s) (C : Fin s → ℕ → Fin M → ZMod 2)
    {c : Fin r → ℝ} (hc : c ≠ 0) :
    netMeasure s {ω : NetSpace s | ∑ k : Fin r, c k * wRow hs C ω k.val = 0} = 0 := by
  let b₀ : Fin s := ⟨0, hs⟩
  let C₀ : ℕ → Fin M → ZMod 2 := C b₀
  let wCoord : CoordScrambleSpace → ℕ → ℝ := fun ω₀ k =>
    ((k + 1).factorial : ℝ)⁻¹ *
      (((2 ^ M : ℕ) : ℝ)⁻¹ * (∑ i : Fin (2 ^ M), (dyadicReal (scrambledBit C₀ ω₀ i)) ^ (k + 1)) -
        1 / ((k + 2 : ℕ) : ℝ))
  have hwCoord_eq : ∀ (ω : NetSpace s) (k : ℕ), wRow hs C ω k = wCoord (ω b₀) k := fun _ _ => rfl
  let E : Set CoordScrambleSpace := {ω₀ | ∑ k : Fin r, c k * wCoord ω₀ k.val = 0}
  have hwCoord_m : ∀ k : ℕ, Measurable (fun ω₀ : CoordScrambleSpace => wCoord ω₀ k) := fun k =>
    measurable_const_mul_real _ (measurable_sub_real
      (measurable_const_mul_real _ (measurable_finset_sum_real Finset.univ _ fun i _ =>
        measurable_pow_real (measurable_dyadicReal.comp (measurable_scrambledBit C₀ i)) (k + 1)))
      measurable_const)
  have hE_m : MeasurableSet E :=
    (measurable_finset_sum_real Finset.univ _ fun k _ =>
      measurable_const_mul_real (c k) (hwCoord_m k.val)) (measurableSet_singleton_real 0)
  suffices hcoord : coordScrambleMeasure E = 0 by
    have hpre : {ω : NetSpace s | ∑ k : Fin r, c k * wRow hs C ω k.val = 0} =
        (fun ω : NetSpace s => ω b₀) ⁻¹' E := by ext ω; rfl
    rw [hpre]
    exact finPiProb_coord_null (fun _ : Fin s => coordScrambleMeasure) b₀ hE_m hcoord
  -- Pick maximal index `k_max : Fin r` with `c k_max ≠ 0`
  let S_nz : Finset (Fin r) := Finset.univ.filter fun k => c k ≠ 0
  have hSnz_ne : S_nz.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hc; ext k
    by_contra hck
    have : k ∈ S_nz := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hck⟩
    rw [hemp] at this; exact Finset.notMem_empty k this
  let k_max : Fin r := S_nz.max' hSnz_ne
  have hkmax_ne : c k_max ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S_nz hSnz_ne)).2
  have hck_zero_of_gt : ∀ k : Fin r, k_max < k → c k = 0 := by
    intro k hk
    by_contra hck
    have hle := Finset.le_max' S_nz k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hck⟩)
    exact not_lt_of_ge hle hk
  -- Condition on `L ∈ {L | (zeroRows C₀ L).Infinite}` via Tonelli
  change probExpect lowerTriMeasure (fun L => shiftMeasure {D : ShiftSpace | (L, D) ∈ E}) = 0
  have hslice_m :
    IsUnitMeasurable (fun L : LowerTriSpace => shiftMeasure {D : ShiftSpace | (L, D) ∈ E}) :=
    isUnitMeasurable_slice shiftMeasure hE_m
  have hSgood_m : MeasurableSet {L : LowerTriSpace | (zeroRows C₀ L).Infinite} :=
    (measurableSet_zeroRows_finite C₀).compl
  have hSgood_c : lowerTriMeasure ({L : LowerTriSpace | (zeroRows C₀ L).Infinite}ᶜ) = 0 := by
    have heq : ({L : LowerTriSpace | (zeroRows C₀ L).Infinite}ᶜ) =
      {L : LowerTriSpace | (zeroRows C₀ L).Finite} := by
      ext L; exact not_not
    rw [heq]; exact zeroRows_infinite_ae C₀
  rw [probExpect_congr_ae lowerTriMeasure hslice_m (IsUnitMeasurable.of_const 0 (zero_le))
      hSgood_m hSgood_c, probExpect_const lowerTriMeasure 0 (zero_le)]
  intro L hL_inf
  -- Fix `L` with infinite zero-row set `S := zeroRows C₀ L`
  let S : Set ℕ := zeroRows C₀ L
  have : Infinite {ℓ : ℕ // ℓ ∈ S} := Set.infinite_coe_iff.mpr hL_inf
  have hED_m : MeasurableSet {D : ShiftSpace | (L, D) ∈ E} :=
    hE_m.preimage measurable_prodMk_left
  let e_sp := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ℕ => ZMod 2) (· ∈ S)
  let μS : ProbMeas ({ℓ : ℕ // ℓ ∈ S} → ZMod 2) :=
    cantorProb fun _ => ProbMeas.uniformFintype (ZMod 2)
  let μSc : ProbMeas ({ℓ : ℕ // ℓ ∉ S} → ZMod 2) :=
    cantorProb fun _ => ProbMeas.uniformFintype (ZMod 2)
  rw [show shiftMeasure {D : ShiftSpace | (L, D) ∈ E} =
      (prodProb μS μSc).map e_sp.symm e_sp.symm.measurable {D : ShiftSpace | (L, D) ∈ E} from
    cantorProb_split_pred (fun _ : ℕ => ProbMeas.uniformFintype (ZMod 2)) (· ∈ S) hED_m]
  change prodProb μS μSc (e_sp.symm ⁻¹' {D : ShiftSpace | (L, D) ∈ E}) = 0
  rw [prodProb_symm μS μSc (e_sp.symm.measurable hED_m)]
  change probExpect μSc (fun D_Sc => μS {D_S | (L, e_sp.symm (D_S, D_Sc)) ∈ E}) = 0
  suffices hinner : ∀ D_Sc : {ℓ : ℕ // ℓ ∉ S} → ZMod 2,
      μS {D_S | (L, e_sp.symm (D_S, D_Sc)) ∈ E} = 0 by
    simp_rw [hinner]
    exact probExpect_const μSc 0 (zero_le)
  intro D_Sc
  -- Carry-free decoupling: for every `i`, `dyadicReal (scrambledBit C₀ (L, D) i) = a_i + U_S D_S`
  let padS : ({ℓ : ℕ // ℓ ∈ S} → ZMod 2) → ShiftSpace := fun D_S ℓ =>
    if h : ℓ ∈ S then D_S ⟨ℓ, h⟩ else 0
  let padSc : Fin (2 ^ M) → ShiftSpace := fun i ℓ =>
    if h : ℓ ∈ S then 0 else
      (∑ c : Fin M, scrambledGenMatrix C₀ L ℓ c * indexBit M i c) + D_Sc ⟨ℓ, h⟩
  let a : Fin (2 ^ M) → ℝ := fun i => dyadicReal (padSc i)
  let U_S : ({ℓ : ℕ // ℓ ∈ S} → ZMod 2) → ℝ := fun D_S => dyadicReal (padS D_S)
  have hdecouple : ∀ (D_S : {ℓ : ℕ // ℓ ∈ S} → ZMod 2) (i : Fin (2 ^ M)),
      dyadicReal (scrambledBit C₀ (L, e_sp.symm (D_S, D_Sc)) i) = a i + U_S D_S := by
    intro D_S i
    dsimp only [a, U_S]
    unfold dyadicReal
    rw [← (summable_dyadicTerm (padSc i)).tsum_add (summable_dyadicTerm (padS D_S))]
    refine tsum_congr fun ℓ => ?_
    by_cases hℓ : ℓ ∈ S
    · have hzero : ∀ c : Fin M, scrambledGenMatrix C₀ L ℓ c = 0 := hℓ
      have hbit : scrambledBit C₀ (L, e_sp.symm (D_S, D_Sc)) i ℓ = D_S ⟨ℓ, hℓ⟩ := by
        unfold scrambledBit
        have hsum0 : ∑ c : Fin M, scrambledGenMatrix C₀ L ℓ c * indexBit M i c = 0 :=
          Finset.sum_eq_zero fun c _ => by rw [hzero c, zero_mul]
        rw [hsum0, zero_add]
        simp [e_sp, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, hℓ]
      simp [hbit, padSc, padS, hℓ]
    · have hbit : scrambledBit C₀ (L, e_sp.symm (D_S, D_Sc)) i ℓ =
          (∑ c : Fin M, scrambledGenMatrix C₀ L ℓ c * indexBit M i c) + D_Sc ⟨ℓ, hℓ⟩ := by
        unfold scrambledBit
        congr 1
        simp [e_sp, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, hℓ]
      simp [hbit, padSc, padS, hℓ]
  -- Express `∑ k, c k * wCoord (L, D) k` as a degree-`(k_max + 1)` polynomial in `u = U_S D_S`
  let coeff : Fin (k_max.val + 2) → ℝ := fun m =>
    if m.val = 0 then
      ∑ k : Fin r, if k ≤ k_max then
        c k * ((k.val + 1).factorial : ℝ)⁻¹ *
          (((2 ^ M : ℕ) : ℝ)⁻¹ * (∑ i : Fin (2 ^ M), (a i) ^ (k.val + 1)) -
            1 / ((k.val + 2 : ℕ) : ℝ))
      else 0
    else
      ∑ k : Fin r, if k ≤ k_max ∧ m.val ≤ k.val + 1 then
        c k * ((k.val + 1).factorial : ℝ)⁻¹ *
          (((2 ^ M : ℕ) : ℝ)⁻¹ * ∑ i : Fin (2 ^ M),
            (a i) ^ (k.val + 1 - m.val) * (((k.val + 1).choose m.val : ℕ) : ℝ))
      else 0
  have hcoeff_lead : coeff (Fin.last (k_max.val + 1)) ≠ 0 := by
    have hval : coeff (Fin.last (k_max.val + 1)) = c k_max * ((k_max.val + 1).factorial : ℝ)⁻¹ := by
      dsimp only [coeff]
      have hne0 : (Fin.last (k_max.val + 1) : Fin (k_max.val + 2)).val ≠ 0 := by simp
      rw [ite_eq_right hne0]
      rw [Finset.sum_eq_single k_max]
      · simp only [le_refl, Fin.val_last, true_and, ↓reduceIte, Nat.sub_self, pow_zero,
          Nat.choose_self, Nat.cast_one, mul_one, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        have hnz : ((2 ^ M : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp
      · intro k _ hkne
        have hnot :
          ¬ (k ≤ k_max ∧ (Fin.last (k_max.val + 1) : Fin (k_max.val + 2)).val ≤ k.val + 1) := by
          rintro ⟨h1, h2⟩
          rw [Fin.val_last] at h2
          exact hkne (Fin.ext (le_antisymm h1 (Nat.succ_le_succ_iff.mp h2)))
        rw [ite_eq_right hnot]
      · intro h; exact (h (Finset.mem_univ k_max)).elim
    rw [hval]
    exact mul_ne_zero hkmax_ne (inv_ne_zero (by positivity))
  have hpoly_eq : ∀ D_S : {ℓ : ℕ // ℓ ∈ S} → ZMod 2,
      (∑ k : Fin r, c k * wCoord (L, e_sp.symm (D_S, D_Sc)) k.val) =
        ∑ m : Fin (k_max.val + 2), coeff m * (U_S D_S) ^ m.val := by
    intro D_S
    set u := U_S D_S
    have hlhs : ∑ k : Fin r, c k * wCoord (L, e_sp.symm (D_S, D_Sc)) k.val =
        ∑ k : Fin r, if k ≤ k_max then
          c k * ((k.val + 1).factorial : ℝ)⁻¹ *
            (((2 ^ M : ℕ) : ℝ)⁻¹ * (∑ i : Fin (2 ^ M), (a i + u) ^ (k.val + 1)) -
              1 / ((k.val + 2 : ℕ) : ℝ))
        else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k ≤ k_max
      · rw [ite_eq_left hk]
        dsimp only [wCoord]
        simp_rw [hdecouple D_S]
        ring
      · rw [ite_eq_right hk, hck_zero_of_gt k (not_le.mp hk), zero_mul]
    rw [hlhs, Fin.sum_univ_succ]
    -- `m = 0` term plus `m = j.succ` terms
    have hm0 : coeff 0 * u ^ (0 : Fin (k_max.val + 2)).val =
        ∑ k : Fin r, if k ≤ k_max then
          c k * ((k.val + 1).factorial : ℝ)⁻¹ *
            (((2 ^ M : ℕ) : ℝ)⁻¹ * (∑ i : Fin (2 ^ M), (a i) ^ (k.val + 1)) -
              1 / ((k.val + 2 : ℕ) : ℝ))
        else 0 := by simp [coeff]
    have hmsucc : ∑ j : Fin (k_max.val + 1), coeff j.succ * u ^ j.succ.val =
        ∑ k : Fin r, if k ≤ k_max then
          c k * ((k.val + 1).factorial : ℝ)⁻¹ *
            (((2 ^ M : ℕ) : ℝ)⁻¹ * ∑ i : Fin (2 ^ M),
              ∑ m ∈ Finset.range (k.val + 1),
                (a i) ^ (k.val + 1 - (m + 1)) * (((k.val + 1).choose (m + 1) : ℕ) : ℝ) *
                  u ^ (m + 1))
        else 0 := by
      have hstep : ∀ j : Fin (k_max.val + 1),
          coeff j.succ * u ^ j.succ.val =
          ∑ k : Fin r, if k ≤ k_max ∧ j.val + 1 ≤ k.val + 1 then
            c k * ((k.val + 1).factorial : ℝ)⁻¹ *
              (((2 ^ M : ℕ) : ℝ)⁻¹ * ∑ i : Fin (2 ^ M),
                (a i) ^ (k.val + 1 - (j.val + 1)) * (((k.val + 1).choose (j.val + 1) : ℕ) : ℝ) *
                  u ^ (j.val + 1))
          else 0 := by
        intro j
        have hne0 : (j.succ : Fin (k_max.val + 2)).val ≠ 0 := by simp
        dsimp only [coeff]; rw [ite_eq_right hne0, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Fin.val_succ]
        split_ifs
        · simp only [Finset.sum_mul, mul_assoc]
        · ring
      simp_rw [hstep]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k ≤ k_max
      · rw [ite_eq_left hk]
        have hfilt : (∑ j : Fin (k_max.val + 1), if k ≤ k_max ∧ j.val + 1 ≤ k.val + 1 then
              c k * ((k.val + 1).factorial : ℝ)⁻¹ *
                (((2 ^ M : ℕ) : ℝ)⁻¹ * ∑ i : Fin (2 ^ M),
                  (a i) ^ (k.val + 1 - (j.val + 1)) * (((k.val + 1).choose (j.val + 1) : ℕ) : ℝ) *
                    u ^ (j.val + 1))
            else 0) =
            ∑ m ∈ Finset.range (k.val + 1),
              c k * ((k.val + 1).factorial : ℝ)⁻¹ *
                (((2 ^ M : ℕ) : ℝ)⁻¹ * ∑ i : Fin (2 ^ M),
                  (a i) ^ (k.val + 1 - (m + 1)) * (((k.val + 1).choose (m + 1) : ℕ) : ℝ) *
                    u ^ (m + 1)) := by
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun j _ => j.val)
            (fun j hj =>
              Finset.mem_range.mpr
              (Nat.lt_succ_of_le (Nat.succ_le_succ_iff.mp (Finset.mem_filter.mp hj).2.2)))
            (fun _ _ _ _ h => Fin.ext h)
            (fun m hm => ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) (Nat.succ_le_succ hk)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk,
                Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))⟩, rfl⟩)
            (fun _ _ => rfl)
        rw [hfilt, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
      · rw [ite_eq_right hk]
        exact Finset.sum_eq_zero fun j _ => ite_eq_right fun h => hk h.1
    rw [hm0, hmsucc, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k ≤ k_max
    · rw [ite_eq_left hk, ite_eq_left hk, ite_eq_left hk]
      have hbin : ∀ i : Fin (2 ^ M),
          (a i + u) ^ (k.val + 1) = (a i) ^ (k.val + 1) +
            ∑ m ∈ Finset.range (k.val + 1),
              (a i) ^ (k.val + 1 - (m + 1)) * (((k.val + 1).choose (m + 1) : ℕ) : ℝ) *
                u ^ (m + 1) := by
        intro i
        rw [add_comm (a i) u, add_pow, Finset.sum_range_succ']
        simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun m _ => by ring
      simp_rw [hbin, Finset.sum_add_distrib]
      ring
    · rw [ite_eq_right hk, ite_eq_right hk, ite_eq_right hk, add_zero]
  -- Root set in `ℝ` is finite, hence its preimage under `U_S` is finite in `{ℓ // ℓ ∈ S} → ZMod 2`
  let Z : Set ℝ := {u : ℝ | ∑ m : Fin (k_max.val + 2), coeff m * u ^ m.val = 0}
  have hZ_fin : Z.Finite := poly_roots_finite (k_max.val + 1) coeff hcoeff_lead
  have hpadS_inj : Function.Injective padS := by
    intro x₁ x₂ heq; ext ⟨ℓ, hℓ⟩
    have h := congr_fun heq ℓ
    simpa [padS, hℓ] using h
  have hpre_fin : {D_S : {ℓ : ℕ // ℓ ∈ S} → ZMod 2 | (L, e_sp.symm (D_S, D_Sc)) ∈ E}.Finite := by
    have heq : {D_S : {ℓ : ℕ // ℓ ∈ S} → ZMod 2 | (L, e_sp.symm (D_S, D_Sc)) ∈ E} =
        padS ⁻¹' (⋃ u ∈ Z, {b : ShiftSpace | dyadicReal b = u}) := by
      ext D_S
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_iUnion, E, Z]
      rw [hpoly_eq D_S]
      exact ⟨fun h => ⟨U_S D_S, h, rfl⟩, fun ⟨u, hu, hEq⟩ => by simpa [U_S, hEq] using hu⟩
    rw [heq]
    exact (hZ_fin.biUnion fun u _ => dyadicReal_fiber_finite u).preimage hpadS_inj.injOn
  -- Every finite set in the infinite Cantor space `{ℓ // ℓ ∈ S} → ZMod 2` has `μS = 0`
  have hsing0 : ∀ x : {ℓ : ℕ // ℓ ∈ S} → ZMod 2,
      MeasurableSet ({x} : Set ({ℓ : ℕ // ℓ ∈ S} → ZMod 2)) ∧ μS {x} = 0 := by
    intro x
    have hms : MeasurableSet ({x} : Set ({ℓ : ℕ // ℓ ∈ S} → ZMod 2)) := by
      have h : ({x} : Set ({ℓ : ℕ // ℓ ∈ S} → ZMod 2)) =
          ⋂ ℓ : {ℓ : ℕ // ℓ ∈ S}, (fun y => y ℓ) ⁻¹' {x ℓ} := by
        ext y; simp [funext_iff]
      rw [h]; exact MeasurableSet.iInter fun ℓ => (measurable_pi_apply ℓ) MeasurableSet.of_discrete
    refine ⟨hms,
      cantorProb_singleton_eq_zero _ x (fun ℓ => (uniformFintype_zmod2_singleton (x ℓ)).le) hms⟩
  have hfin_eq : {D_S : {ℓ : ℕ // ℓ ∈ S} → ZMod 2 | (L, e_sp.symm (D_S, D_Sc)) ∈ E} =
      ⋃ x ∈ hpre_fin.toFinset, ({x} : Set ({ℓ : ℕ // ℓ ∈ S} → ZMod 2)) := by
    ext x; simp
  rw [hfin_eq]
  apply le_antisymm _ (zero_le)
  calc μS (⋃ x ∈ hpre_fin.toFinset, ({x} : Set ({ℓ : ℕ // ℓ ∈ S} → ZMod 2)))
      ≤ ∑ x ∈ hpre_fin.toFinset, μS {x} := μS.biUnion_finset_le _ _ fun x _ => (hsing0 x).1
    _ = ∑ _x ∈ hpre_fin.toFinset, (0 : ℝ≥0∞) := Finset.sum_congr rfl fun x _ => (hsing0 x).2
    _ = 0 := by simp

/-! #### Gram-Determinant Linear Algebra and Almost-Sure Invertibility of `wMat` -/

lemma exists_mulVec_eq_zero_of_lt {d r : ℕ} (hdr : d < r)
    (B : Matrix (Fin d) (Fin r) ℝ) :
    ∃ c : Fin r → ℝ, c ≠ 0 ∧ B *ᵥ c = 0 := by
  let cols : Fin r → (Fin d → ℝ) := fun k i => B i k
  have hnot : ¬ LinearIndependent ℝ cols := by
    intro hli
    have hcard := hli.fintype_card_le_finrank
    have hfin : Module.finrank ℝ (Fin d → ℝ) = d := by
      simp [Module.finrank_eq_card_basis (Pi.basisFun ℝ (Fin d))]
    rw [Fintype.card_fin, hfin] at hcard
    omega
  obtain ⟨c, hsum, k₀, hk₀⟩ := Fintype.not_linearIndependent_iff.mp hnot
  refine ⟨c, fun h0 => hk₀ (by rw [h0]; rfl), funext fun i => ?_⟩
  have hi := congr_fun hsum i
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, cols] at hi
  simpa [Matrix.mulVec, dotProduct, mul_comm] using hi

lemma exists_mulVec_eq_zero_of_det_eq_zero {n : ℕ}
    {G : Matrix (Fin n) (Fin n) ℝ} (hdet : G.det = 0) :
    ∃ α : Fin n → ℝ, α ≠ 0 ∧ G *ᵥ α = 0 := by
  by_contra h
  push Not at h
  have hinj : Function.Injective (Matrix.toLin' G) := by
    intro x y hxy
    have hsub : G *ᵥ (x - y) = 0 := by
      have : Matrix.toLin' G (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      simpa [Matrix.mulVecLin_apply] using this
    exact sub_eq_zero.mp (by by_contra hne; exact h (x - y) hne hsub)
  have hsurj : Function.Surjective (Matrix.toLin' G) := LinearMap.surjective_of_injective hinj
  obtain ⟨L, hL⟩ :=
    (Matrix.toLin' G).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj)
  let H : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix' L
  have hGH : G * H = 1 := by
    apply (Matrix.toLin').injective
    change (G * H).mulVecLin = (1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin
    rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_one,
      show H.mulVecLin = L from LinearMap.mulVecLin_toMatrix' L]
    exact hL
  exact Matrix.det_ne_zero_of_right_inverse hGH hdet

lemma gram_step_hyperplane {d r : ℕ} (B : Matrix (Fin d) (Fin r) ℝ) (w : Fin r → ℝ)
    {c : Fin r → ℝ} (hBc : B *ᵥ c = 0)
    (hdetB : (B * Bᵀ).det ≠ 0)
    (hdetB' : (Matrix.of (Fin.snoc B w) * (Matrix.of (Fin.snoc B w))ᵀ).det = 0) :
    ∑ k : Fin r, c k * w k = 0 := by
  let B' : Matrix (Fin (d + 1)) (Fin r) ℝ := Matrix.of (Fin.snoc B w)
  have hsnoc_c : ∀ i : Fin d, (Fin.snoc B w : Fin (d + 1) → Fin r → ℝ) i.castSucc = B i :=
    fun i => Fin.snoc_castSucc (α := fun _ : Fin (d + 1) => Fin r → ℝ) w B i
  have hsnoc_l : (Fin.snoc B w : Fin (d + 1) → Fin r → ℝ) (Fin.last d) = w :=
    Fin.snoc_last (α := fun _ : Fin (d + 1) => Fin r → ℝ) w B
  obtain ⟨α, hα_ne, hGα⟩ := exists_mulVec_eq_zero_of_det_eq_zero hdetB'
  let v : Fin r → ℝ := B'ᵀ *ᵥ α
  have hv_sq : ∑ k : Fin r, (v k) ^ 2 = 0 := by
    have hdot : dotProduct v v = dotProduct α ((B' * B'ᵀ) *ᵥ α) := by
      calc dotProduct v v
          = dotProduct (B'ᵀ *ᵥ α) v := rfl
        _ = dotProduct (α ᵥ* B') v := by rw [Matrix.mulVec_transpose]
        _ = dotProduct α (B' *ᵥ v) := (Matrix.dotProduct_mulVec α B' v).symm
        _ = dotProduct α ((B' * B'ᵀ) *ᵥ α) := by rw [Matrix.mulVec_mulVec]
    rw [hGα, dotProduct_zero] at hdot
    simpa [dotProduct, sq] using hdot
  have hv0 : ∀ k : Fin r, v k = 0 := by
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (v k)).mp hv_sq
    intro k; exact sq_eq_zero_iff.mp (hall k (Finset.mem_univ k))
  have hα_last : α (Fin.last d) ≠ 0 := by
    intro hlast0
    let α₀ : Fin d → ℝ := fun i => α i.castSucc
    have hα₀_ne : α₀ ≠ 0 := by
      intro h0; apply hα_ne; ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact hlast0
      · exact congr_fun h0 j
    have hBTα₀ : Bᵀ *ᵥ α₀ = 0 := by
      ext k
      have hvk := hv0 k
      simp only [v, Matrix.mulVec, dotProduct, Matrix.transpose_apply, B', Matrix.of_apply,
        Fin.sum_univ_castSucc, hsnoc_c, hsnoc_l, hlast0, mul_zero, add_zero] at hvk
      simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, α₀] using hvk
    have hG₀ : (B * Bᵀ) *ᵥ α₀ = 0 := by rw [← Matrix.mulVec_mulVec, hBTα₀, Matrix.mulVec_zero]
    have hinv := congrArg (fun u => (B * Bᵀ)⁻¹ *ᵥ u) hG₀
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetB),
      Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
    exact hα₀_ne hinv
  have hsum0 : ∑ k : Fin r, v k * c k = 0 :=
    Finset.sum_eq_zero fun k _ => by rw [hv0 k, zero_mul]
  have hdot_c : ∑ k : Fin r, v k * c k = α (Fin.last d) * ∑ k : Fin r, c k * w k := by
    calc ∑ k : Fin r, v k * c k
        = dotProduct (B'ᵀ *ᵥ α) c := rfl
      _ = dotProduct (α ᵥ* B') c := by rw [Matrix.mulVec_transpose]
      _ = dotProduct α (B' *ᵥ c) := (Matrix.dotProduct_mulVec α B' c).symm
      _ = (∑ i : Fin d, α i.castSucc * (B' *ᵥ c) i.castSucc) +
        α (Fin.last d) * (B' *ᵥ c) (Fin.last d) :=
          Fin.sum_univ_castSucc _
      _ = (∑ i : Fin d, α i.castSucc * (B *ᵥ c) i) + α (Fin.last d) * ∑ k : Fin r, c k * w k := by
          congr 1
          · refine Finset.sum_congr rfl fun i _ => ?_
            congr 1; simp [B', Matrix.mulVec, dotProduct, hsnoc_c]
          · congr 1
            simp [B', Matrix.mulVec, dotProduct, hsnoc_l, mul_comm]
      _ = α (Fin.last d) * ∑ k : Fin r, c k * w k := by
          simp [hBc]
  rw [hdot_c] at hsum0
  exact (mul_eq_zero.mp hsum0).resolve_left hα_last

/-- Almost surely under `replicateMeasure s r`, the random response matrix `wMat hs C Ω` is
invertible. -/
theorem W_mat_det_ne_zero_ae {s M r : ℕ} (hs : 1 ≤ s) (C : Fin s → ℕ → Fin M → ZMod 2) :
    replicateMeasure s r {Ω : ReplicateSpace s r | (wMat hs C Ω).det = 0} = 0 := by
  let subMat : ∀ (d : ℕ) (_hd : d ≤ r), ReplicateSpace s r → Matrix (Fin d) (Fin r) ℝ :=
    fun d hd Ω => Matrix.of fun i k => wRow hs C (Ω ⟨i.val, Nat.lt_of_lt_of_le i.isLt hd⟩) k.val
  let gramDet : ∀ (d : ℕ) (_hd : d ≤ r), ReplicateSpace s r → ℝ :=
    fun d hd Ω => (subMat d hd Ω * (subMat d hd Ω)ᵀ).det
  have hgram_m : ∀ (d : ℕ) (hd : d ≤ r), Measurable (gramDet d hd) := by
    intro d hd
    refine measurable_matrix_det (fun Ω => subMat d hd Ω * (subMat d hd Ω)ᵀ) fun i j => ?_
    change Measurable (fun Ω : ReplicateSpace s r =>
      ∑ k : Fin r, wRow hs C (Ω ⟨i.val, Nat.lt_of_lt_of_le i.isLt hd⟩) k.val *
        wRow hs C (Ω ⟨j.val, Nat.lt_of_lt_of_le j.isLt hd⟩) k.val)
    exact measurable_finset_sum_real Finset.univ _ fun k _ =>
      measurable_mul_real
        ((measurable_W_row hs C k.val).comp (measurable_pi_apply (⟨i.val,
          Nat.lt_of_lt_of_le i.isLt hd⟩ :
          Fin r)))
        ((measurable_W_row hs C k.val).comp (measurable_pi_apply (⟨j.val,
          Nat.lt_of_lt_of_le j.isLt hd⟩ :
          Fin r)))
  have hind : ∀ (d : ℕ) (hd : d ≤ r),
      replicateMeasure s r {Ω : ReplicateSpace s r | gramDet d hd Ω = 0} = 0 := by
    intro d
    induction d with
    | zero =>
      intro hd
      have hempty : {Ω : ReplicateSpace s r | gramDet 0 hd Ω = 0} = ∅ := by
        ext Ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, gramDet]
        rw [Matrix.det_isEmpty]; exact one_ne_zero
      rw [hempty, (replicateMeasure s r).empty]
    | succ d ih =>
      intro hd1
      have hd : d ≤ r := Nat.le_of_succ_le hd1
      have hdr : d < r := Nat.lt_of_succ_le hd1
      let A_d : Set (ReplicateSpace s r) := {Ω | gramDet d hd Ω = 0}
      let A_d1 : Set (ReplicateSpace s r) := {Ω | gramDet (d + 1) hd1 Ω = 0}
      have hAd_m : MeasurableSet A_d := (hgram_m d hd) (measurableSet_singleton_real 0)
      have hAd1_m : MeasurableSet A_d1 := (hgram_m (d + 1) hd1) (measurableSet_singleton_real 0)
      have hdiff0 : replicateMeasure s r (A_d1 \ A_d) = 0 := by
        -- Split `ReplicateSpace s r` at replicate index `j_d = ⟨d, hdr⟩`
        obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
        subst hr'
        let j_d : Fin (r' + 1) := ⟨d, hdr⟩
        let e_r := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r' + 1) => NetSpace s) j_d
        rw [show replicateMeasure s (r' + 1) (A_d1 \ A_d) =
            (prodProb (netMeasure s) (finPiProb fun _ : Fin r' => netMeasure s)).map e_r.symm
              e_r.symm.measurable (A_d1 \ A_d) from
          finPiProb_piFinSuccAbove (fun _ : Fin (r' + 1) => netMeasure s) j_d (hAd1_m.diff hAd_m)]
        change prodProb (netMeasure s) (finPiProb fun _ : Fin r' => netMeasure s)
          (e_r.symm ⁻¹' (A_d1 \ A_d)) = 0
        rw [prodProb_symm (netMeasure s) (finPiProb fun _ : Fin r' => netMeasure s)
          (e_r.symm.measurable (hAd1_m.diff hAd_m))]
        change probExpect (finPiProb fun _ : Fin r' => netMeasure s)
          (fun Ω_rest => netMeasure s {ω : NetSpace s | e_r.symm (ω, Ω_rest) ∈ A_d1 \ A_d}) = 0
        suffices hslice : ∀ Ω_rest : Fin r' → NetSpace s,
            netMeasure s {ω : NetSpace s | e_r.symm (ω, Ω_rest) ∈ A_d1 \ A_d} = 0 by
          simp_rw [hslice]
          exact probExpect_const _ 0 (zero_le)
        intro Ω_rest
        -- Notice `subMat d hd (e_r.symm (ω, Ω_rest))` is independent of `ω`
        let Ω₀ : ReplicateSpace s (r' + 1) := e_r.symm (fun _ => (fun _ _ => 0, fun _ => 0), Ω_rest)
        let B : Matrix (Fin d) (Fin (r' + 1)) ℝ := subMat d hd Ω₀
        have hsub_eq : ∀ ω : NetSpace s, subMat d hd (e_r.symm (ω, Ω_rest)) = B := by
          intro ω; ext i k
          have hne : (⟨i.val, Nat.lt_of_lt_of_le i.isLt hd⟩ : Fin (r' + 1)) ≠ j_d := by
            intro heq; have := congrArg Fin.val heq; dsimp only [j_d] at this; omega
          obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq hne
          simp [subMat, B, Ω₀, ← hq, e_r, MeasurableEquiv.piFinSuccAbove_symm_apply]
        have hsnoc_eq : ∀ ω : NetSpace s,
            subMat (d + 1) hd1 (e_r.symm (ω, Ω_rest)) =
              Matrix.of (Fin.snoc B (fun k : Fin (r' + 1) => wRow hs C ω k.val)) := by
          intro ω; ext i k
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · simp only [subMat, Matrix.of_apply, Fin.val_last]
            rw [Fin.snoc_last (α := fun _ : Fin (d + 1) => Fin (r' + 1) → ℝ)
              (fun k => wRow hs C ω k.val) B]
            change wRow hs C (e_r.symm (ω, Ω_rest) j_d) k.val = wRow hs C ω k.val
            simp [e_r, MeasurableEquiv.piFinSuccAbove_symm_apply]
          · simp only [Matrix.of_apply]
            rw [Fin.snoc_castSucc (α := fun _ : Fin (d + 1) => Fin (r' + 1) → ℝ)
              (fun k => wRow hs C ω k.val) B i']
            have h := congrFun (congrFun (hsub_eq ω) i') k
            simpa [subMat] using h
        by_cases hdetB : (B * Bᵀ).det = 0
        · have hemp : {ω : NetSpace s | e_r.symm (ω, Ω_rest) ∈ A_d1 \ A_d} = ∅ := by
            ext ω; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, A_d, gramDet, hsub_eq ω,
              hdetB, not_true_eq_false, and_false, Set.mem_empty_iff_false]
          rw [hemp, (netMeasure s).empty]
        · obtain ⟨c, hc_ne, hBc⟩ := exists_mulVec_eq_zero_of_lt hdr B
          have hsub_hyp : {ω : NetSpace s | e_r.symm (ω, Ω_rest) ∈ A_d1 \ A_d} ⊆
              {ω : NetSpace s | ∑ k : Fin (r' + 1), c k * wRow hs C ω k.val = 0} := by
            intro ω hω
            have h1 : (Matrix.of (Fin.snoc B (fun k => wRow hs C ω k.val)) *
                (Matrix.of (Fin.snoc B (fun k => wRow hs C ω k.val)))ᵀ).det = 0 := by
              have h := hω.1
              simp only [A_d1, Set.mem_ofPred_eq, gramDet, hsnoc_eq ω] at h
              exact h
            exact gram_step_hyperplane B (fun k => wRow hs C ω k.val) hBc hdetB h1
          have hm_sl : MeasurableSet {ω : NetSpace s | e_r.symm (ω, Ω_rest) ∈ A_d1 \ A_d} :=
            (e_r.symm.measurable (hAd1_m.diff hAd_m)).preimage measurable_prodMk_right
          have hm_hyp :
            MeasurableSet {ω : NetSpace s | ∑ k : Fin (r' + 1), c k * wRow hs C ω k.val = 0} :=
            (measurable_finset_sum_real Finset.univ _ fun k _ =>
              measurable_const_mul_real (c k) (measurable_W_row hs C k.val))
              (measurableSet_singleton_real 0)
          exact le_antisymm
            (((netMeasure s).mono hm_sl hm_hyp hsub_hyp).trans_eq (hyperplane_null hs C hc_ne))
            (zero_le)
      have hsub_u : A_d1 ⊆ A_d ∪ (A_d1 \ A_d) := by
        intro Ω hΩ
        by_cases h : Ω ∈ A_d
        · exact Or.inl h
        · exact Or.inr ⟨hΩ, h⟩
      exact le_antisymm
        (((replicateMeasure s r).mono hAd1_m (hAd_m.union (hAd1_m.diff hAd_m)) hsub_u).trans_eq
          ((replicateMeasure s r).union_null hAd_m (hAd1_m.diff hAd_m) (ih hd) hdiff0))
        (zero_le)
  have heq_r : {Ω : ReplicateSpace s r | (wMat hs C Ω).det = 0} =
      {Ω : ReplicateSpace s r | gramDet r le_rfl Ω = 0} := by
    ext Ω
    have hW : subMat r le_rfl Ω = wMat hs C Ω := by ext j k; rfl
    simp only [Set.mem_ofPred_eq, gramDet, hW, Matrix.det_mul, Matrix.det_transpose,
      mul_self_eq_zero]
  rw [heq_r]
  exact hind r le_rfl

/-! ### Section 6: Total-Variation Collapse, Infinite-Diameter Event, and Unconditional
Impossibility -/

/-! #### Elementary Helpers: Decay, Measurability of Inverses/Limits, and `ENNReal` `limsup` -/

open Classical in
lemma measurable_inv_real {α : Type*} [MeasurableSpace α] {f : α → ℝ} (hf : Measurable f) :
    Measurable (fun x => (f x)⁻¹) := by
  suffices hinv : Measurable (fun y : ℝ => y⁻¹) from hinv.comp hf
  change @Measurable ℝ ℝ (borelMS ℝ) (borelMS ℝ) (fun y : ℝ => y⁻¹)
  refine measurable_generateFrom fun U hU => ?_
  have hU' : IsOpen U := hU
  have hopen : IsOpen (({(0 : ℝ)}ᶜ : Set ℝ) ∩ (fun y : ℝ => y⁻¹) ⁻¹' U) := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨hy0, hyU⟩
    have h1 : (fun z : ℝ => z⁻¹) ⁻¹' U ∈ 𝓝 y :=
      (continuousAt_inv₀ hy0).preimage_mem_nhds (hU'.mem_nhds hyU)
    have h2 : ({(0 : ℝ)}ᶜ : Set ℝ) ∈ 𝓝 y := isOpen_compl_singleton.mem_nhds hy0
    exact Filter.inter_mem h2 h1
  have hsplit : (fun y : ℝ => y⁻¹) ⁻¹' U =
      (({(0 : ℝ)}ᶜ : Set ℝ) ∩ (fun y : ℝ => y⁻¹) ⁻¹' U) ∪
      (if (0 : ℝ) ∈ U then {(0 : ℝ)} else ∅) := by
    ext y
    by_cases hy : y = 0
    · subst hy; simp [inv_zero]
    · simp [hy]
  rw [hsplit]
  refine (measurableSet_of_isOpen hopen).union ?_
  split_ifs
  · exact measurableSet_singleton_real 0
  · exact MeasurableSet.empty

lemma ring_inverse_real (x : ℝ) : Ring.inverse x = x⁻¹ := by
  by_cases hx : x = 0
  · subst hx; simp
  · exact mul_left_cancel₀ hx (by
      rw [Ring.mul_inverse_cancel _ (isUnit_iff_ne_zero.mpr hx), mul_inv_cancel₀ hx])

lemma measurable_matrix_inv_entry {α : Type*} [MeasurableSpace α] {n : ℕ}
    (M : α → Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ i j : Fin n, Measurable (fun x => M x i j)) (i j : Fin n) :
    Measurable (fun x => (M x)⁻¹ i j) := by
  have heq : (fun x => (M x)⁻¹ i j) =
      fun x => ((M x).det)⁻¹ * ((M x).updateRow j (Pi.single i 1)).det := by
    ext x
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, ring_inverse_real, Matrix.adjugate_apply]
  rw [heq]
  refine measurable_mul_real (measurable_inv_real (measurable_matrix_det M hM)) ?_
  refine measurable_matrix_det (fun x => (M x).updateRow j (Pi.single i 1)) fun p q => ?_
  by_cases hp : p = j
  · subst hp
    have hc : (fun x => (M x).updateRow p (Pi.single i (1 : ℝ)) p q) =
        fun _ => (Pi.single i (1 : ℝ) : Fin n → ℝ) q := by
      ext x; exact congr_fun Matrix.updateRow_self q
    rw [hc]; exact measurable_const
  · have hne : (fun x => (M x).updateRow j (Pi.single i (1 : ℝ)) p q) = fun x => M x p q := by
      ext x; exact congr_fun (Matrix.updateRow_ne hp) q
    rw [hne]; exact hM p q


end SolveAll.QMCConfidenceIntervalsNoEnvelope

end

end Papers.qmc_ci_bounds
