module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Graph-Structured Multiple Risk Control via Iterative Score Thresholding",
Hexagon 2612.01051v1 (30 November 2026), https://hexagonmath.org/2612.01051v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/multirisk-dag-lean/tree/057c9e5bc11d43a2172bc567cdeacb096b2f16a1
-/

public import Papers.multirisk_dag.Part01

/-!
# Graph-Structured Multiple Risk Control via Iterative Score Thresholding (Part 2)

Part 2 of 10 of the Lean 4 formalization of Hexagon `2612.01051v1`.
-/

namespace Papers.multirisk_dag

@[expose] public section

open scoped BigOperators
open Filter Topology
namespace SolveAll.GraphStructuredMultipleRiskControl
section ProbabilityInfrastructure

/-- Self-contained Hoeffding upper-tail inequality for i.i.d. bounded random variables `X ∈ [0,
V]`. -/
lemma hoeffding_upper {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : ProbSpace Ω} {P₀ : ProbSpace α} {n : ℕ} (hn : 0 < n) {Z : Ω → Fin n → α}
    (hZ : IsIID P P₀ Z) {X : α → ℝ} {V ε : ℝ} (hX : IsBoundedMeasurable X)
    (hX0 : ∀ z, 0 ≤ X z) (hXV : ∀ z, X z ≤ V) (hV : 0 < V) (hε : 0 ≤ ε) :
    P.prob {ω | ε ≤ (∑ r : Fin n, (X (Z ω r) - P₀.E X)) / (n : ℝ)} ≤
      expReal (-(n : ℝ) * ε ^ 2 / (2 * V ^ 2)) := by
  set μ := P₀.E X
  set t := ε / V ^ 2
  have ht : 0 ≤ t := div_nonneg hε (sq_nonneg V)
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hX_meas : ∀ r : Fin n, IsBoundedMeasurable (fun ω => X (Z ω r) - μ) := by
    intro r
    refine ⟨measurable_sub_real (hX.1.comp (hZ.meas r)) measurable_const, ?_⟩
    obtain ⟨B, hB⟩ := hX.2
    exact ⟨B + |μ|, fun ω => le_trans (abs_sub _ _) (add_le_add (hB _) le_rfl)⟩
  have hsum_bm : IsBoundedMeasurable (fun ω => ∑ r : Fin n, (X (Z ω r) - μ)) :=
    IsBoundedMeasurable.finset_sum Finset.univ (fun r _ => hX_meas r)
  have hexp_bm : IsBoundedMeasurable (fun ω => expReal (t * ∑ r : Fin n, (X (Z ω r) - μ))) :=
    (hsum_bm.smul t).expReal_comp
  have hA_meas : MeasurableSet {ω | ε ≤ (∑ r : Fin n, (X (Z ω r) - μ)) / (n : ℝ)} := by
    have heq : {ω | ε ≤ (∑ r : Fin n, (X (Z ω r) - μ)) / (n : ℝ)} =
        {ω | (n : ℝ) * ε ≤ ∑ r : Fin n, (X (Z ω r) - μ)} := by
      ext ω; simp [le_div_iff₀ hnR, mul_comm]
    rw [heq]
    exact measurableSet_le_real measurable_const hsum_bm.1
  have hB_meas : MeasurableSet
      {ω | expReal (t * ((n : ℝ) * ε)) ≤ expReal (t * ∑ r : Fin n, (X (Z ω r) - μ))} :=
    measurableSet_le_real measurable_const hexp_bm.1
  have hsub : {ω | ε ≤ (∑ r : Fin n, (X (Z ω r) - μ)) / (n : ℝ)} ⊆
      {ω | expReal (t * ((n : ℝ) * ε)) ≤ expReal (t * ∑ r : Fin n, (X (Z ω r) - μ))} := by
    intro ω hω
    have h1 : (n : ℝ) * ε ≤ ∑ r : Fin n, (X (Z ω r) - μ) := by
      have := (le_div_iff₀ hnR).mp hω
      linarith
    exact expReal_mono (mul_le_mul_of_nonneg_left h1 ht)
  have hmarkov :=
    P.markov_ineq hexp_bm (fun ω => le_of_lt (expReal_pos _)) (expReal_pos (t * ((n : ℝ) * ε)))
  have hprod_eq : (fun ω => expReal (t * ∑ r : Fin n, (X (Z ω r) - μ))) =
      fun ω => ∏ r : Fin n, expReal (t * (X (Z ω r) - μ)) := by
    ext ω
    rw [Finset.mul_sum]
    -- `expReal (∑ r ∈ s, a r) = ∏ r ∈ s, expReal (a r)`
    have haux : ∀ (s : Finset (Fin n)) (a : Fin n → ℝ),
        expReal (∑ r ∈ s, a r) = ∏ r ∈ s, expReal (a r) := by
      intro s a
      classical
      induction s using Finset.induction_on with
      | empty => simp [expReal_zero]
      | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, expReal_add, ih]
    exact haux Finset.univ _
  have hfactor : P.E (fun ω => expReal (t * ∑ r : Fin n, (X (Z ω r) - μ))) =
      ∏ _r : Fin n, P₀.E (fun z => expReal (t * (X z - μ))) := by
    rw [hprod_eq]
    exact hZ.prod_indep (fun _ z => expReal (t * (X z - μ)))
      (fun _ => ((hX.sub (IsBoundedMeasurable.const μ)).smul t).expReal_comp)
  have hmgf_each : P₀.E (fun z => expReal (t * (X z - μ))) ≤ expReal (t ^ 2 * V ^ 2 / 2) :=
    mgf_bounded_le P₀ hX hX0 hXV hV t
  have hmgf_nonneg : 0 ≤ P₀.E (fun z => expReal (t * (X z - μ))) :=
    P₀.E_nonneg (((hX.sub (IsBoundedMeasurable.const μ)).smul t).expReal_comp)
      (fun _ => le_of_lt (expReal_pos _))
  have hprod_le : (∏ _r : Fin n, P₀.E (fun z => expReal (t * (X z - μ)))) ≤
      expReal ((n : ℝ) * (t ^ 2 * V ^ 2 / 2)) := by
    calc (∏ _r : Fin n, P₀.E (fun z => expReal (t * (X z - μ))))
        ≤ ∏ _r : Fin n, expReal (t ^ 2 * V ^ 2 / 2) :=
          Finset.prod_le_prod₀ (fun _ _ => hmgf_nonneg) (fun _ _ => hmgf_each)
      _ = expReal (∑ _r : Fin n, (t ^ 2 * V ^ 2 / 2)) := by
          have haux : ∀ (s : Finset (Fin n)) (c : ℝ),
              (∏ _r ∈ s, expReal c) = expReal (∑ _r ∈ s, c) := by
            intro s c; classical
            induction s using Finset.induction_on with
            | empty => simp [expReal_zero]
            | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, expReal_add, ih]
          exact haux Finset.univ _
      _ = expReal ((n : ℝ) * (t ^ 2 * V ^ 2 / 2)) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc P.prob {ω | ε ≤ (∑ r : Fin n, (X (Z ω r) - μ)) / (n : ℝ)}
      ≤ P.prob {ω | expReal (t * ((n : ℝ) * ε)) ≤ expReal (t * ∑ r : Fin n, (X (Z ω r) - μ))} :=
        P.prob_mono hA_meas hB_meas hsub
    _ ≤ P.E (fun ω => expReal (t * ∑ r : Fin n, (X (Z ω r) - μ))) / expReal (t * ((n : ℝ) * ε)) :=
        hmarkov
    _ ≤ expReal ((n : ℝ) * (t ^ 2 * V ^ 2 / 2)) / expReal (t * ((n : ℝ) * ε)) := by
        rw [hfactor]
        exact div_le_div_of_nonneg_right hprod_le (le_of_lt (expReal_pos _))
    _ = expReal ((n : ℝ) * (t ^ 2 * V ^ 2 / 2) - t * ((n : ℝ) * ε)) := by
        rw [← expReal_sub]
    _ = expReal (-(n : ℝ) * ε ^ 2 / (2 * V ^ 2)) := by
        congr 1
        simp only [t]
        field_simp [ne_of_gt hV]
        ring

/-- Self-contained Hoeffding lower-tail inequality for `X ∈ [0, V]` (by applying upper tail to `V
- X`). -/
lemma hoeffding_lower {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : ProbSpace Ω} {P₀ : ProbSpace α} {n : ℕ} (hn : 0 < n) {Z : Ω → Fin n → α}
    (hZ : IsIID P P₀ Z) {X : α → ℝ} {V ε : ℝ} (hX : IsBoundedMeasurable X)
    (hX0 : ∀ z, 0 ≤ X z) (hXV : ∀ z, X z ≤ V) (hV : 0 < V) (hε : 0 ≤ ε) :
    P.prob {ω | ε ≤ (∑ r : Fin n, (P₀.E X - X (Z ω r))) / (n : ℝ)} ≤
      expReal (-(n : ℝ) * ε ^ 2 / (2 * V ^ 2)) := by
  let Y : α → ℝ := fun z => V - X z
  have hVX : IsBoundedMeasurable Y := (IsBoundedMeasurable.const V).sub hX
  have hEVX : P₀.E Y = V - P₀.E X := by
    rw [P₀.E_sub (IsBoundedMeasurable.const V) hX, P₀.E_const]
  have hset : {ω | ε ≤ (∑ r : Fin n, (P₀.E X - X (Z ω r))) / (n : ℝ)} =
      {ω | ε ≤ (∑ r : Fin n, (Y (Z ω r) - P₀.E Y)) / (n : ℝ)} := by
    ext ω
    have hsum : (∑ r : Fin n, (P₀.E X - X (Z ω r))) =
        ∑ r : Fin n, (Y (Z ω r) - P₀.E Y) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only [Y]; rw [hEVX]; ring
    simp only [Set.mem_ofPred_eq, hsum]
  rw [hset]
  exact hoeffding_upper (X := Y) hn hZ hVX (fun z => sub_nonneg.mpr (hXV z))
    (fun z => by dsimp only [Y]; linarith [hX0 z]) hV hε

/-- Scalar Hoeffding union bound over any finite index set `s : Finset ι` (handles `Vmax = 0`
cleanly). -/
lemma scalar_hoeffding_union_upper {Ω α ι : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : ProbSpace Ω} {P₀ : ProbSpace α} {n : ℕ} (hn : 0 < n) {Z : Ω → Fin n → α}
    (hZ : IsIID P P₀ Z) (s : Finset ι) {X : ι → α → ℝ} {V : ι → ℝ} {δ M' : ℝ}
    (hδ0 : 0 < δ) (hδM : δ ≤ M') (hM : (s.card : ℝ) ≤ M')
    (hX : ∀ a ∈ s, IsBoundedMeasurable (X a))
    (hX0 : ∀ a ∈ s, ∀ z, 0 ≤ X a z) (hXV : ∀ a ∈ s, ∀ z, X a z ≤ V a)
    (hV0 : ∀ a ∈ s, 0 ≤ V a) :
    P.prob (⋃ a ∈ s, {ω | V a * Real.sqrt (2 * logReal (M' / δ) / (n : ℝ)) <
        (∑ r : Fin n, (X a (Z ω r) - P₀.E (X a))) / (n : ℝ)}) ≤ δ := by
  have hMpos : 0 < M' := lt_of_lt_of_le hδ0 hδM
  set τ := Real.sqrt (2 * logReal (M' / δ) / (n : ℝ))
  have hτ0 : 0 ≤ τ := Real.sqrt_nonneg _
  have hlog0 : 0 ≤ logReal (M' / δ) := logReal_nonneg ((one_le_div hδ0).mpr hδM)
  have hmeas_a : ∀ a ∈ s, MeasurableSet
      {ω | V a * τ < (∑ r : Fin n, (X a (Z ω r) - P₀.E (X a))) / (n : ℝ)} := by
    intro a ha
    have hsum : Measurable (fun ω => (∑ r : Fin n, (X a (Z ω r) - P₀.E (X a))) / (n : ℝ)) := by
      have h1 : Measurable (fun ω => ∑ r : Fin n, (X a (Z ω r) - P₀.E (X a))) :=
        measurable_finset_sum_real Finset.univ fun r _ =>
          measurable_sub_real ((hX a ha).1.comp (hZ.meas r)) measurable_const
      simpa [div_eq_mul_inv, mul_comm] using measurable_const_mul_real ((n : ℝ)⁻¹) h1
    exact measurableSet_lt_real measurable_const hsum
  have hunion := P.prob_biUnion_finset_le s hmeas_a
  have heach : ∀ a ∈ s,
      P.prob {ω | V a * τ < (∑ r : Fin n, (X a (Z ω r) - P₀.E (X a))) / (n : ℝ)} ≤ δ / M' := by
    intro a ha
    rcases eq_or_lt_of_le (hV0 a ha) with hVa0 | hVapos
    · have hempty : {ω | V a * τ < (∑ r : Fin n, (X a (Z ω r) - P₀.E (X a))) / (n : ℝ)} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        have hXa_zero : ∀ z, X a z = 0 := fun z => le_antisymm (by
          linarith [hXV a ha z]) (hX0 a ha z)
        have hE0 : P₀.E (X a) = 0 := by
          have : X a = fun _ => (0 : ℝ) := funext hXa_zero
          rw [this, P₀.E_const]
        simp [← hVa0, hXa_zero, hE0]
      rw [hempty]
      unfold ProbSpace.prob
      have hind0 : indSet (∅ : Set Ω) = fun _ => (0 : ℝ) := by ext ω; simp [indSet]
      rw [hind0, P.E_const]
      exact div_nonneg (le_of_lt hδ0) (le_of_lt hMpos)
    · have hmeas_le : MeasurableSet
          {ω | V a * τ ≤ (∑ r : Fin n, (X a (Z ω r) - P₀.E (X a))) / (n : ℝ)} := by
        have hsum : Measurable (fun ω => (∑ r : Fin n, (X a (Z ω r) - P₀.E (X a))) / (n : ℝ)) := by
          have h1 : Measurable (fun ω => ∑ r : Fin n, (X a (Z ω r) - P₀.E (X a))) :=
            measurable_finset_sum_real Finset.univ fun r _ =>
              measurable_sub_real ((hX a ha).1.comp (hZ.meas r)) measurable_const
          simpa [div_eq_mul_inv, mul_comm] using measurable_const_mul_real ((n : ℝ)⁻¹) h1
        exact measurableSet_le_real measurable_const hsum
      have hsub : {ω | V a * τ < (∑ r : Fin n, (X a (Z ω r) - P₀.E (X a))) / (n : ℝ)} ⊆
          {ω | V a * τ ≤ (∑ r : Fin n, (X a (Z ω r) - P₀.E (X a))) / (n : ℝ)} := by
        intro ω hω
        exact le_of_lt (Set.mem_ofPred_eq.mp hω)
      have htail := hoeffding_upper hn hZ (hX a ha) (hX0 a ha) (hXV a ha) hVapos
        (mul_nonneg (le_of_lt hVapos) hτ0)
      have hsq : τ ^ 2 = 2 * logReal (M' / δ) / (n : ℝ) :=
        Real.sq_sqrt (div_nonneg (by linarith) (by positivity))
      have hexp_eq : expReal (-(n : ℝ) * (V a * τ) ^ 2 / (2 * (V a) ^ 2)) = δ / M' := by
        have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
        have hVne : V a ≠ 0 := ne_of_gt hVapos
        have harg : -(n : ℝ) * (V a * τ) ^ 2 / (2 * (V a) ^ 2) = -logReal (M' / δ) := by
          rw [mul_pow, hsq]
          field_simp [hnR, hVne]
        rw [harg, expReal_neg, expReal_logReal (div_pos hMpos hδ0), inv_div]
      rw [hexp_eq] at htail
      exact le_trans (P.prob_mono (hmeas_a a ha) hmeas_le hsub) htail
  calc P.prob (⋃ a ∈ s, {ω | V a * τ < (∑ r : Fin n, (X a (Z ω r) - P₀.E (X a))) / (n : ℝ)})
      ≤ ∑ a ∈ s, P.prob {ω | V a * τ < (∑ r : Fin n, (X a (Z ω r) - P₀.E (X a))) / (n : ℝ)} :=
        hunion
    _ ≤ ∑ _a ∈ s, (δ / M') := Finset.sum_le_sum heach
    _ = (s.card : ℝ) * (δ / M') := by simp [nsmul_eq_mul]
    _ ≤ M' * (δ / M') := mul_le_mul_of_nonneg_right hM (div_nonneg (le_of_lt hδ0) (le_of_lt hMpos))
    _ = δ := mul_div_cancel₀ δ (ne_of_gt hMpos)

lemma scalar_hoeffding_union_lower {Ω α ι : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : ProbSpace Ω} {P₀ : ProbSpace α} {n : ℕ} (hn : 0 < n) {Z : Ω → Fin n → α}
    (hZ : IsIID P P₀ Z) (s : Finset ι) {X : ι → α → ℝ} {V : ι → ℝ} {δ M' : ℝ}
    (hδ0 : 0 < δ) (hδM : δ ≤ M') (hM : (s.card : ℝ) ≤ M')
    (hX : ∀ a ∈ s, IsBoundedMeasurable (X a))
    (hX0 : ∀ a ∈ s, ∀ z, 0 ≤ X a z) (hXV : ∀ a ∈ s, ∀ z, X a z ≤ V a)
    (hV0 : ∀ a ∈ s, 0 ≤ V a) :
    P.prob (⋃ a ∈ s, {ω | V a * Real.sqrt (2 * logReal (M' / δ) / (n : ℝ)) <
        (∑ r : Fin n, (P₀.E (X a) - X a (Z ω r))) / (n : ℝ)}) ≤ δ := by
  let Y : ι → α → ℝ := fun a z => V a - X a z
  have hVX : ∀ a ∈ s, IsBoundedMeasurable (Y a) :=
    fun a ha => (IsBoundedMeasurable.const (V a)).sub (hX a ha)
  have hEqEach : ∀ a ∈ s, ∀ ω,
      (∑ r : Fin n, (P₀.E (X a) - X a (Z ω r))) =
      ∑ r : Fin n, (Y a (Z ω r) - P₀.E (Y a)) := by
    intro a ha ω
    have hEV : P₀.E (Y a) = V a - P₀.E (X a) := by
      rw [P₀.E_sub (IsBoundedMeasurable.const (V a)) (hX a ha), P₀.E_const]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [Y]; rw [hEV]; ring
  have hset : (⋃ a ∈ s, {ω | V a * Real.sqrt (2 * logReal (M' / δ) / (n : ℝ)) <
        (∑ r : Fin n, (P₀.E (X a) - X a (Z ω r))) / (n : ℝ)}) =
      (⋃ a ∈ s, {ω | V a * Real.sqrt (2 * logReal (M' / δ) / (n : ℝ)) <
        (∑ r : Fin n, (Y a (Z ω r) - P₀.E (Y a))) / (n : ℝ)}) := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, ha, hlt⟩; exact ⟨a, ha, by rwa [← hEqEach a ha ω]⟩
    · rintro ⟨a, ha, hlt⟩; exact ⟨a, ha, by rwa [hEqEach a ha ω]⟩
  rw [hset]
  exact scalar_hoeffding_union_upper (X := Y) hn hZ s hδ0 hδM hM hVX
    (fun a ha z => sub_nonneg.mpr (hXV a ha z))
    (fun a ha z => by dsimp only [Y]; linarith [hX0 a ha z]) hV0

end ProbabilityInfrastructure

/-!
## Section 2: DAG Structural Infrastructure
-/

section DAGInfrastructure

/-- A topologically ordered directed acyclic graph on `Fin m`:
    parent sets `pa j` satisfy `u ∈ pa j → u < j`. -/
structure DAG (m : ℕ) where
  /-- Field `pa` of `DAG`. -/
  pa : Fin m → Finset (Fin m)
  topo : ∀ j u, u ∈ pa j → u < j

namespace DAG

variable {m : ℕ} (G : DAG m)

/-- Ancestor set `anc j` defined by well-founded strong recursion on `j.val`. -/
def anc (j : Fin m) : Finset (Fin m) :=
  G.pa j ∪ (G.pa j).attach.biUnion (fun u => anc u.val)
termination_by j.val
decreasing_by exact G.topo j u.val u.property

/-- Children set `ch u = {v | u ∈ pa v}`. -/
def ch (u : Fin m) : Finset (Fin m) :=
  Finset.univ.filter (fun v => u ∈ G.pa v)

/-- Longest-path depth `depth j` from sources, defined by strong recursion on `j.val`. -/
def depth (j : Fin m) : ℕ :=
  if (G.pa j).Nonempty then
    1 + (G.pa j).attach.sup (fun u => depth u.val)
  else 0
termination_by j.val
decreasing_by exact G.topo j u.val u.property

/-- Longest-path height `height u` to sinks, defined by downward recursion on `m - 1 - u.val`. -/
def height (u : Fin m) : ℕ :=
  if (G.ch u).Nonempty then
    1 + (G.ch u).attach.sup (fun v => height v.val)
  else 0
termination_by m - 1 - u.val
decreasing_by
  have hv' : u ∈ G.pa v.val := (Finset.mem_filter.mp v.property).2
  have hlt : u.val < v.val.val := G.topo v.val u hv'
  have _ : v.val.val < m := v.val.isLt
  omega

/-- Graph depth `D = max_j height j` (equals `max_j depth j` when `m ≥ 1`). -/
def graphDepth : ℕ :=
  Finset.univ.sup G.height

/-- Ancestor layer width `W_anc(j) = max_{r < depth j} |{u ∈ anc j | depth u = r}|`. -/
def ancLayerWidth (j : Fin m) : ℕ :=
  (Finset.range (G.depth j)).sup (fun r => ((G.anc j).filter (fun u => G.depth u = r)).card)

/-- Global ancestor layer width `W = max_j W_anc(j)`. -/
def globalWidth : ℕ :=
  Finset.univ.sup G.ancLayerWidth

lemma anc_eq (j : Fin m) :
    G.anc j = G.pa j ∪ (G.pa j).biUnion G.anc := by
  rw [anc]
  congr 1
  ext w
  simp

lemma pa_subset_anc (j : Fin m) : G.pa j ⊆ G.anc j := by
  rw [anc_eq]
  exact Finset.subset_union_left

lemma anc_lt {j u : Fin m} (hu : u ∈ G.anc j) : u < j := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    rw [anc_eq, Finset.mem_union, Finset.mem_biUnion] at hu
    rcases hu with hpa | ⟨v, hv, huv⟩
    · exact G.topo j u hpa
    · exact lt_trans (ih v (G.topo j v hv) huv) (G.topo j v hv)

lemma anc_trans {j u w : Fin m} (hw : w ∈ G.anc u) (hu : u ∈ G.anc j) : w ∈ G.anc j := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    rw [anc_eq, Finset.mem_union, Finset.mem_biUnion] at hu ⊢
    rcases hu with hpa | ⟨v, hv, huv⟩
    · exact Or.inr ⟨u, hpa, hw⟩
    · exact Or.inr ⟨v, hv, ih v (G.topo j v hv) huv⟩

lemma mem_ch_iff (u v : Fin m) : v ∈ G.ch u ↔ u ∈ G.pa v := by
  simp [ch]

lemma depth_ge_succ_of_pa {j u : Fin m} (hu : u ∈ G.pa j) : G.depth u + 1 ≤ G.depth j := by
  conv_rhs => rw [depth]
  have hne : (G.pa j).Nonempty := ⟨u, hu⟩
  rw [ite_eq_left hne]
  have hle : G.depth u ≤ (G.pa j).attach.sup (fun x => G.depth x.val) :=
    Finset.le_sup (f := fun x : {x // x ∈ G.pa j} => G.depth x.val) (Finset.mem_attach _ ⟨u, hu⟩)
  omega

lemma depth_lt_of_anc {j u : Fin m} (hu : u ∈ G.anc j) : G.depth u + 1 ≤ G.depth j := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    rw [anc_eq, Finset.mem_union, Finset.mem_biUnion] at hu
    rcases hu with hpa | ⟨v, hv, huv⟩
    · exact G.depth_ge_succ_of_pa hpa
    · have h1 := ih v (G.topo j v hv) huv
      have h2 := G.depth_ge_succ_of_pa hv
      omega

lemma height_ge_succ_of_pa {j u : Fin m} (hu : u ∈ G.pa j) : G.height j + 1 ≤ G.height u := by
  conv_rhs => rw [height]
  have hj : j ∈ G.ch u := (G.mem_ch_iff u j).mpr hu
  have hne : (G.ch u).Nonempty := ⟨j, hj⟩
  rw [ite_eq_left hne]
  have hle : G.height j ≤ (G.ch u).attach.sup (fun x => G.height x.val) :=
    Finset.le_sup (f := fun x : {x // x ∈ G.ch u} => G.height x.val) (Finset.mem_attach _ ⟨j, hj⟩)
  omega

lemma height_gt_of_anc {j u : Fin m} (hu : u ∈ G.anc j) : G.height j + 1 ≤ G.height u := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    rw [anc_eq, Finset.mem_union, Finset.mem_biUnion] at hu
    rcases hu with hpa | ⟨v, hv, huv⟩
    · exact G.height_ge_succ_of_pa hpa
    · have h1 := ih v (G.topo j v hv) huv
      have h2 := G.height_ge_succ_of_pa hv
      omega

lemma depth_eq_zero_iff (j : Fin m) : G.depth j = 0 ↔ G.pa j = ∅ := by
  rw [depth]
  split_ifs with h
  · constructor
    · intro h0; omega
    · intro he; rw [he] at h; exact absurd h (by simp)
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

lemma exists_pa_depth_eq {j : Fin m} (h : 0 < G.depth j) :
    ∃ u ∈ G.pa j, G.depth j = G.depth u + 1 := by
  have hne : (G.pa j).Nonempty := by
    by_contra hemp
    have := (G.depth_eq_zero_iff j).mpr (Finset.not_nonempty_iff_eq_empty.mp hemp)
    omega
  have hne_att : (G.pa j).attach.Nonempty := by
    obtain ⟨u, hu⟩ := hne
    exact ⟨⟨u, hu⟩, Finset.mem_attach _ _⟩
  obtain ⟨⟨u, hu⟩, _, hsup⟩ :=
    Finset.exists_mem_eq_sup (G.pa j).attach hne_att (fun x => G.depth x.val)
  refine ⟨u, hu, ?_⟩
  conv_lhs => rw [depth]
  rw [ite_eq_left hne, hsup]
  dsimp only
  omega

lemma exists_ch_height_eq {u : Fin m} (h : 0 < G.height u) :
    ∃ v ∈ G.ch u, G.height u = G.height v + 1 := by
  have hne : (G.ch u).Nonempty := by
    by_contra hemp
    rw [height, ite_eq_right hemp] at h
    omega
  have hne_att : (G.ch u).attach.Nonempty := by
    obtain ⟨v, hv⟩ := hne
    exact ⟨⟨v, hv⟩, Finset.mem_attach _ _⟩
  obtain ⟨⟨v, hv⟩, _, hsup⟩ :=
    Finset.exists_mem_eq_sup (G.ch u).attach hne_att (fun x => G.height x.val)
  refine ⟨v, hv, ?_⟩
  conv_lhs => rw [height]
  rw [ite_eq_left hne, hsup]
  dsimp only
  omega

lemma exists_height_ge_depth_add_height (j : Fin m) :
    ∃ s : Fin m, G.depth j + G.height j ≤ G.height s := by
  suffices ∀ k : ℕ, ∀ j : Fin m, G.depth j = k → ∃ s : Fin m, k + G.height j ≤ G.height s by
    exact this (G.depth j) j rfl
  intro k
  induction k with
  | zero => intro j _; exact ⟨j, by omega⟩
  | succ k ih =>
    intro j hj
    obtain ⟨u, hu, hdu⟩ := G.exists_pa_depth_eq (by omega : 0 < G.depth j)
    have hhu : G.height j + 1 ≤ G.height u := G.height_ge_succ_of_pa hu
    obtain ⟨s, hs⟩ := ih u (by omega)
    exact ⟨s, by omega⟩

lemma exists_depth_ge_height_add_depth (u : Fin m) :
    ∃ t : Fin m, G.height u + G.depth u ≤ G.depth t := by
  suffices ∀ k : ℕ, ∀ u : Fin m, G.height u = k → ∃ t : Fin m, k + G.depth u ≤ G.depth t by
    exact this (G.height u) u rfl
  intro k
  induction k with
  | zero => intro u _; exact ⟨u, by omega⟩
  | succ k ih =>
    intro u hu
    obtain ⟨v, hv, hhv⟩ := G.exists_ch_height_eq (by omega : 0 < G.height u)
    have hdv : G.depth u + 1 ≤ G.depth v := G.depth_ge_succ_of_pa ((G.mem_ch_iff u v).mp hv)
    obtain ⟨t, ht⟩ := ih v (by omega)
    exact ⟨t, by omega⟩

lemma max_height_eq_max_depth : G.graphDepth = Finset.univ.sup G.depth := by
  unfold graphDepth
  apply le_antisymm
  · refine Finset.sup_le fun u _ => ?_
    obtain ⟨t, ht⟩ := G.exists_depth_ge_height_add_depth u
    exact le_trans (by omega) (Finset.le_sup (f := G.depth) (Finset.mem_univ t))
  · refine Finset.sup_le fun j _ => ?_
    obtain ⟨s, hs⟩ := G.exists_height_ge_depth_add_height j
    exact le_trans (by omega) (Finset.le_sup (f := G.height) (Finset.mem_univ s))

lemma depth_le_val (j : Fin m) : G.depth j ≤ j.val := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    by_cases h0 : G.depth j = 0
    · omega
    · obtain ⟨u, hu, hdu⟩ := G.exists_pa_depth_eq (Nat.pos_of_ne_zero h0)
      have hlt : u < j := G.topo j u hu
      have hiu := ih u hlt
      have hval : u.val < j.val := hlt
      omega

lemma graphDepth_le_pred (hm : 0 < m) : G.graphDepth ≤ m - 1 := by
  rw [max_height_eq_max_depth]
  refine Finset.sup_le fun j _ => ?_
  have := G.depth_le_val j
  have := j.isLt
  omega

lemma height_le_graphDepth (j : Fin m) : G.height j ≤ G.graphDepth :=
  Finset.le_sup (f := G.height) (Finset.mem_univ j)

lemma depth_le_graphDepth (j : Fin m) : G.depth j ≤ G.graphDepth := by
  rw [max_height_eq_max_depth]
  exact Finset.le_sup (f := G.depth) (Finset.mem_univ j)

lemma tableSize_mono_le : ∑ j : Fin m, (G.height j + 1) ≤ m * (G.graphDepth + 1) := by
  calc ∑ j : Fin m, (G.height j + 1)
      ≤ ∑ _j : Fin m, (G.graphDepth + 1) :=
        Finset.sum_le_sum fun j _ => Nat.add_le_add_right (G.height_le_graphDepth j) 1
    _ = m * (G.graphDepth + 1) := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]

lemma tableSize_signed_le : ∑ j : Fin m, (2 * G.height j + 1) ≤ m * (2 * G.graphDepth + 1) := by
  calc ∑ j : Fin m, (2 * G.height j + 1)
      ≤ ∑ _j : Fin m, (2 * G.graphDepth + 1) :=
        Finset.sum_le_sum fun j _ => by have := G.height_le_graphDepth j; omega
    _ = m * (2 * G.graphDepth + 1) := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]

lemma anc_layer_card_le (j : Fin m) {r : ℕ} (hr : r < G.depth j) :
    ((G.anc j).filter (fun u => G.depth u = r)).card ≤ G.ancLayerWidth j :=
  Finset.le_sup (f := fun r => ((G.anc j).filter (fun u => G.depth u = r)).card)
    (Finset.mem_range.mpr hr)

lemma anc_layer_width_mono {j u : Fin m} (hu : u ∈ G.anc j) :
    G.ancLayerWidth u ≤ G.ancLayerWidth j := by
  unfold ancLayerWidth
  refine Finset.sup_le fun r hr => ?_
  have hr_u : r < G.depth u := Finset.mem_range.mp hr
  have hr_j : r < G.depth j := by have := G.depth_lt_of_anc hu; omega
  have hsub : (G.anc u).filter (fun w => G.depth w = r) ⊆
      (G.anc j).filter (fun w => G.depth w = r) := by
    intro w hw
    rw [Finset.mem_filter] at hw ⊢
    exact ⟨G.anc_trans hw.1 hu, hw.2⟩
  exact le_trans (Finset.card_le_card hsub) (G.anc_layer_card_le j hr_j)

lemma ancLayerWidth_le_globalWidth (j : Fin m) : G.ancLayerWidth j ≤ G.globalWidth :=
  Finset.le_sup (f := G.ancLayerWidth) (Finset.mem_univ j)

end DAG

end DAGInfrastructure

/-!
## Section 3: Finite-Breakpoint Generalized Inverse (`genInv`) & Equivalence with `sInf`
-/

section GeneralizedInverse

/-- Right-continuous non-increasing empirical risk step function:
    `evalRisk I s w c lam = c + ∑ r ∈ I, if s r > lam then w r else 0`. -/
noncomputable def evalRisk {ι : Type*} (I : Finset ι) (s w : ι → ℝ) (c lam : ℝ) : ℝ :=
  c + ∑ r ∈ I, if lam < s r then w r else 0

/-- Finite breakpoint set inside `[lamMin, lamMax]`. -/
noncomputable def breakpoints {ι : Type*} (I : Finset ι) (s : ι → ℝ) (lamMin lamMax : ℝ) :
    Finset ℝ := by
  classical
  exact {lamMin, lamMax} ∪ (I.image s).filter (fun x => lamMin ≤ x ∧ x ≤ lamMax)

/-- Feasible breakpoint set for target `τ`, always containing `lamMax`. -/
noncomputable def feasibleBreakpoints {ι : Type*} (I : Finset ι) (s w : ι → ℝ)
    (c lamMin lamMax τ : ℝ) : Finset ℝ := by
  classical
  exact (breakpoints I s lamMin lamMax).filter (fun b => evalRisk I s w c b ≤ τ) ∪ {lamMax}

lemma feasibleBreakpoints_nonempty {ι : Type*} (I : Finset ι) (s w : ι → ℝ)
    (c lamMin lamMax τ : ℝ) :
    (feasibleBreakpoints I s w c lamMin lamMax τ).Nonempty := by
  classical
  exact ⟨lamMax, by simp [feasibleBreakpoints]⟩

/-- Finite-breakpoint generalized inverse: minimum breakpoint `b ∈ [lamMin, lamMax]` with
    `evalRisk I s w c b ≤ τ` (defaulting to `lamMax` if infeasible). Unconditional for all `τ ∈
    ℝ`. -/
noncomputable def genInv {ι : Type*} (I : Finset ι) (s w : ι → ℝ)
    (c lamMin lamMax τ : ℝ) : ℝ :=
  (feasibleBreakpoints I s w c lamMin lamMax τ).min'
    (feasibleBreakpoints_nonempty I s w c lamMin lamMax τ)

lemma evalRisk_anti {ι : Type*} {I : Finset ι} {s w : ι → ℝ} (hw : ∀ r ∈ I, 0 ≤ w r)
    (c : ℝ) {lam₁ lam₂ : ℝ} (hle : lam₁ ≤ lam₂) :
    evalRisk I s w c lam₂ ≤ evalRisk I s w c lam₁ := by
  unfold evalRisk
  refine add_le_add_right (Finset.sum_le_sum fun r hr => ?_) c
  by_cases h2 : lam₂ < s r
  · have h1 : lam₁ < s r := lt_of_le_of_lt hle h2
    simp [h1, h2]
  · simp only [h2, ↓reduceIte]
    split_ifs
    · exact hw r hr
    · exact le_rfl

lemma lamMin_mem_breakpoints {ι : Type*} (I : Finset ι) (s : ι → ℝ) (lamMin lamMax : ℝ) :
    lamMin ∈ breakpoints I s lamMin lamMax := by
  classical simp [breakpoints]

lemma lamMax_mem_breakpoints {ι : Type*} (I : Finset ι) (s : ι → ℝ) (lamMin lamMax : ℝ) :
    lamMax ∈ breakpoints I s lamMin lamMax := by
  classical simp [breakpoints]

lemma mem_breakpoints_Icc {ι : Type*} {I : Finset ι} {s : ι → ℝ} {lamMin lamMax b : ℝ}
    (hdom : lamMin ≤ lamMax) (hb : b ∈ breakpoints I s lamMin lamMax) :
    lamMin ≤ b ∧ b ≤ lamMax := by
  classical
  simp only [breakpoints, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_filter] at hb
  rcases hb with (rfl | rfl) | ⟨_, h1, h2⟩
  · exact ⟨le_rfl, hdom⟩
  · exact ⟨hdom, le_rfl⟩
  · exact ⟨h1, h2⟩

lemma evalRisk_const_on_gap {ι : Type*} (I : Finset ι) (s w : ι → ℝ) (c : ℝ)
    {lamMin lamMax lam : ℝ} (hlo : lamMin ≤ lam) (hhi : lam ≤ lamMax) :
    ∃ b ∈ breakpoints I s lamMin lamMax, b ≤ lam ∧ evalRisk I s w c b = evalRisk I s w c lam := by
  classical
  set B_le := (breakpoints I s lamMin lamMax).filter (fun b => b ≤ lam)
  have hne : B_le.Nonempty :=
    ⟨lamMin, Finset.mem_filter.mpr ⟨lamMin_mem_breakpoints I s lamMin lamMax, hlo⟩⟩
  set b := B_le.max' hne
  have hb_mem : b ∈ B_le := Finset.max'_mem B_le hne
  have hb_B : b ∈ breakpoints I s lamMin lamMax := (Finset.mem_filter.mp hb_mem).1
  have hb_le : b ≤ lam := (Finset.mem_filter.mp hb_mem).2
  have hb_lo : lamMin ≤ b := (mem_breakpoints_Icc (le_trans hlo hhi) hb_B).1
  refine ⟨b, hb_B, hb_le, ?_⟩
  unfold evalRisk
  congr 1
  refine Finset.sum_congr rfl fun r hr => ?_
  have hiff : b < s r ↔ lam < s r := by
    constructor
    · intro hbs
      by_contra hnot
      push Not at hnot
      have hsr_mem : s r ∈ breakpoints I s lamMin lamMax := by
        simp only [breakpoints, Finset.mem_union, Finset.mem_filter, Finset.mem_image]
        exact Or.inr ⟨⟨r, hr, rfl⟩, le_trans hb_lo (le_of_lt hbs), le_trans hnot hhi⟩
      have hsr_le : s r ≤ b :=
        Finset.le_max' B_le (s r) (Finset.mem_filter.mpr ⟨hsr_mem, hnot⟩)
      linarith
    · intro hls; exact lt_of_le_of_lt hb_le hls
  simp [hiff]

lemma genInv_mem_breakpoints {ι : Type*} (I : Finset ι) (s w : ι → ℝ) (c lamMin lamMax τ : ℝ) :
    genInv I s w c lamMin lamMax τ ∈ breakpoints I s lamMin lamMax := by
  classical
  set lamStar := genInv I s w c lamMin lamMax τ
  have hmem : lamStar ∈ feasibleBreakpoints I s w c lamMin lamMax τ :=
    Finset.min'_mem _ (feasibleBreakpoints_nonempty I s w c lamMin lamMax τ)
  simp only [feasibleBreakpoints, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton] at hmem
  rcases hmem with ⟨hb, _⟩ | heq
  · exact hb
  · rw [heq]
    exact lamMax_mem_breakpoints I s lamMin lamMax

lemma genInv_mem_Icc {ι : Type*} (I : Finset ι) (s w : ι → ℝ) (c : ℝ)
    {lamMin lamMax : ℝ} (hdom : lamMin ≤ lamMax) (τ : ℝ) :
    lamMin ≤ genInv I s w c lamMin lamMax τ ∧ genInv I s w c lamMin lamMax τ ≤ lamMax :=
  mem_breakpoints_Icc hdom (genInv_mem_breakpoints I s w c lamMin lamMax τ)

lemma genInv_le_of_eval_le {ι : Type*} {I : Finset ι} {s w : ι → ℝ} {c lamMin lamMax τ lam : ℝ}
    (hlo : lamMin ≤ lam) (hhi : lam ≤ lamMax) (heval : evalRisk I s w c lam ≤ τ) :
    genInv I s w c lamMin lamMax τ ≤ lam := by
  classical
  obtain ⟨b, hbB, hble, hbeq⟩ := evalRisk_const_on_gap I s w c hlo hhi
  have hbF : b ∈ feasibleBreakpoints I s w c lamMin lamMax τ := by
    simp only [feasibleBreakpoints, Finset.mem_union, Finset.mem_filter]
    exact Or.inl ⟨hbB, by linarith⟩
  exact le_trans (Finset.min'_le _ _ hbF) hble

lemma eval_genInv_le_of_lt_lamMax {ι : Type*} {I : Finset ι} {s w : ι → ℝ}
    {c lamMin lamMax τ : ℝ} (hlt : genInv I s w c lamMin lamMax τ < lamMax) :
    evalRisk I s w c (genInv I s w c lamMin lamMax τ) ≤ τ := by
  classical
  have hmem := Finset.min'_mem _ (feasibleBreakpoints_nonempty I s w c lamMin lamMax τ)
  simp only [feasibleBreakpoints, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton] at hmem
  rcases hmem with ⟨_, hle⟩ | heq
  · exact hle
  · exact absurd heq (ne_of_lt hlt)

lemma eval_genInv_le {ι : Type*} {I : Finset ι} {s w : ι → ℝ} {c lamMin lamMax τ : ℝ}
    (hdom : lamMin ≤ lamMax) (hmax : evalRisk I s w c lamMax ≤ τ) :
    evalRisk I s w c (genInv I s w c lamMin lamMax τ) ≤ τ := by
  rcases eq_or_lt_of_le (genInv_mem_Icc I s w c hdom τ).2 with heq | hlt
  · rw [heq]; exact hmax
  · exact eval_genInv_le_of_lt_lamMax hlt

lemma eval_gt_of_lt_genInv {ι : Type*} {I : Finset ι} {s w : ι → ℝ}
    {c lamMin lamMax τ lam : ℝ} (hlo : lamMin ≤ lam) (hhi : lam ≤ lamMax)
    (hlt : lam < genInv I s w c lamMin lamMax τ) :
    τ < evalRisk I s w c lam := by
  by_contra hle
  push Not at hle
  exact not_le_of_gt hlt (genInv_le_of_eval_le hlo hhi hle)

/-- Exact equivalence between `genInv` and `sInf {lam ∈ [lamMin, lamMax] | evalRisk ≤ τ}` (L2.2). -/
lemma genInv_eq_sInf {ι : Type*} (I : Finset ι) (s w : ι → ℝ) (c : ℝ)
    {lamMin lamMax : ℝ} (hdom : lamMin ≤ lamMax) (τ : ℝ) :
    open Classical in
    genInv I s w c lamMin lamMax τ =
      let S := {lam : ℝ | lamMin ≤ lam ∧ lam ≤ lamMax ∧ evalRisk I s w c lam ≤ τ}
      if S.Nonempty then sInf S else lamMax := by
  classical
  dsimp only
  split_ifs with hS
  · set S := {lam : ℝ | lamMin ≤ lam ∧ lam ≤ lamMax ∧ evalRisk I s w c lam ≤ τ}
    set lamStar := genInv I s w c lamMin lamMax τ
    apply le_antisymm
    · refine le_csInf hS fun lam hlam => genInv_le_of_eval_le hlam.1 hlam.2.1 hlam.2.2
    · have hbdd : BddBelow S := ⟨lamMin, fun _ hx => hx.1⟩
      have hmemS : lamStar ∈ S := by
        have hIcc := genInv_mem_Icc I s w c hdom τ
        refine ⟨hIcc.1, hIcc.2, ?_⟩
        rcases eq_or_lt_of_le hIcc.2 with heq | hlt
        · obtain ⟨lam₀, hlo₀, hhi₀, heval₀⟩ := hS
          obtain ⟨b, hbB, hble, hbeq⟩ := evalRisk_const_on_gap I s w c hlo₀ hhi₀
          have hlam_le_b : lamStar ≤ b := by
            have hbF : b ∈ feasibleBreakpoints I s w c lamMin lamMax τ := by
              simp only [feasibleBreakpoints, Finset.mem_union, Finset.mem_filter]
              exact Or.inl ⟨hbB, by linarith⟩
            exact Finset.min'_le _ _ hbF
          have hb_eq : b = lamMax := le_antisymm (le_trans hble hhi₀) (by linarith)
          change lamStar = lamMax at heq
          rw [heq, ← hb_eq, hbeq]
          exact heval₀
        · exact eval_genInv_le_of_lt_lamMax hlt
      exact csInf_le hbdd hmemS
  · rcases eq_or_lt_of_le (genInv_mem_Icc I s w c hdom τ).2 with heq | hlt
    · exact heq
    · exfalso
      have hIcc := genInv_mem_Icc I s w c hdom τ
      exact hS ⟨genInv I s w c lamMin lamMax τ, hIcc.1, hIcc.2, eval_genInv_le_of_lt_lamMax hlt⟩

/-- Offset-shift invariance (L2.2(3)): absorbing offset `c` into target `τ - c`. -/
lemma genInv_shift_offset {ι : Type*} (I : Finset ι) (s w : ι → ℝ) (c lamMin lamMax τ : ℝ) :
    genInv I s w c lamMin lamMax τ = genInv I s w 0 lamMin lamMax (τ - c) := by
  have hfb : feasibleBreakpoints I s w c lamMin lamMax τ =
      feasibleBreakpoints I s w 0 lamMin lamMax (τ - c) := by
    classical
    ext b
    simp only [feasibleBreakpoints, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
    simp only [evalRisk, zero_add]
    exact or_congr_left (and_congr_right fun _ => ⟨fun h => by linarith, fun h => by linarith⟩)
  simp only [genInv, hfb]

/-- Unconditional monotonicity of `genInv` across different index sets, weights, offsets, and
    possibly negative targets `τ₁, τ₂` (L2.4). -/
lemma genInv_mono {ι₁ ι₂ : Type*} {I₁ : Finset ι₁} {I₂ : Finset ι₂}
    {s₁ w₁ : ι₁ → ℝ} {s₂ w₂ : ι₂ → ℝ} {c₁ c₂ lamMin lamMax τ₁ τ₂ : ℝ}
    (hdom : lamMin ≤ lamMax)
    (hle : ∀ lam, lamMin ≤ lam → lam ≤ lamMax →
      evalRisk I₁ s₁ w₁ c₁ lam - τ₁ ≤ evalRisk I₂ s₂ w₂ c₂ lam - τ₂) :
    genInv I₁ s₁ w₁ c₁ lamMin lamMax τ₁ ≤ genInv I₂ s₂ w₂ c₂ lamMin lamMax τ₂ := by
  set lam₂ := genInv I₂ s₂ w₂ c₂ lamMin lamMax τ₂
  have hIcc₂ : lamMin ≤ lam₂ ∧ lam₂ ≤ lamMax := genInv_mem_Icc I₂ s₂ w₂ c₂ hdom τ₂
  change genInv I₁ s₁ w₁ c₁ lamMin lamMax τ₁ ≤ lam₂
  rcases eq_or_lt_of_le hIcc₂.2 with heq | hlt
  · rw [heq]; exact (genInv_mem_Icc I₁ s₁ w₁ c₁ hdom τ₁).2
  · have h2 : evalRisk I₂ s₂ w₂ c₂ lam₂ ≤ τ₂ := eval_genInv_le_of_lt_lamMax hlt
    have h1 : evalRisk I₁ s₁ w₁ c₁ lam₂ ≤ τ₁ := by
      have := hle lam₂ hIcc₂.1 hIcc₂.2
      linarith
    exact genInv_le_of_eval_le hIcc₂.1 hIcc₂.2 h1

/-- Permutation / bijection invariance of `genInv` (L2.5). -/
lemma genInv_perm_inv {ι₁ ι₂ : Type*} {I₁ : Finset ι₁} {I₂ : Finset ι₂}
    (e : ι₁ ≃ ι₂) (hI : I₁.map e.toEmbedding = I₂)
    {s₁ w₁ : ι₁ → ℝ} {s₂ w₂ : ι₂ → ℝ}
    (hs : ∀ r ∈ I₁, s₂ (e r) = s₁ r) (hw : ∀ r ∈ I₁, w₂ (e r) = w₁ r)
    (c lamMin lamMax τ : ℝ) :
    genInv I₁ s₁ w₁ c lamMin lamMax τ = genInv I₂ s₂ w₂ c lamMin lamMax τ := by
  classical
  have heval : ∀ lam, evalRisk I₁ s₁ w₁ c lam = evalRisk I₂ s₂ w₂ c lam := by
    intro lam
    unfold evalRisk
    congr 1
    rw [← hI, Finset.sum_map]
    refine Finset.sum_congr rfl fun r hr => ?_
    simp [hs r hr, hw r hr]
  have hB : breakpoints I₁ s₁ lamMin lamMax = breakpoints I₂ s₂ lamMin lamMax := by
    unfold breakpoints
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_image, ← hI, Finset.mem_map]
    constructor
    · rintro ⟨⟨r, hr, rfl⟩, h1, h2⟩
      exact ⟨⟨e r, ⟨r, hr, rfl⟩, hs r hr⟩, h1, h2⟩
    · rintro ⟨⟨y, ⟨r, hr, rfl⟩, rfl⟩, h1, h2⟩
      exact ⟨⟨r, hr, (hs r hr).symm⟩, h1, h2⟩
  unfold genInv
  congr 1
  unfold feasibleBreakpoints
  simp only [hB, heval]

/-- Unconditional tie-free left-limit lower bound (L2.6): works for ANY `τ ∈ ℝ` (even `τ < 0` or
    `genInv = lamMax`) provided `lamMin < genInv`. -/
lemma eval_genInv_ge_of_tie_free {ι : Type*} {I : Finset ι} {s w : ι →
  ℝ} {c lamMin lamMax τ Wmax : ℝ}
    (hdom : lamMin ≤ lamMax)
    (hinj : ∀ r₁ ∈ I, ∀ r₂ ∈ I, s r₁ = s r₂ → r₁ = r₂)
    (hwmax : ∀ r ∈ I, w r ≤ Wmax) (hW : 0 ≤ Wmax)
    (hgt : lamMin < genInv I s w c lamMin lamMax τ) :
    τ - Wmax < evalRisk I s w c (genInv I s w c lamMin lamMax τ) := by
  classical
  set lamStar := genInv I s w c lamMin lamMax τ
  have hIcc := genInv_mem_Icc I s w c hdom τ
  set B_lt := (breakpoints I s lamMin lamMax).filter (fun b => b < lamStar)
  have hne : B_lt.Nonempty :=
    ⟨lamMin, Finset.mem_filter.mpr ⟨lamMin_mem_breakpoints I s lamMin lamMax, hgt⟩⟩
  set bPrev := B_lt.max' hne
  have hbPrev_lt : bPrev < lamStar := (Finset.mem_filter.mp (Finset.max'_mem B_lt hne)).2
  have hbPrev_ge : lamMin ≤ bPrev :=
    Finset.le_max' B_lt lamMin (Finset.mem_filter.mpr ⟨lamMin_mem_breakpoints I s lamMin lamMax,
      hgt⟩)
  set lam' := (bPrev + lamStar) / 2 with hlam'_def
  have hlam'_lo : lamMin ≤ lam' := by rw [hlam'_def]; linarith
  have hlam'_lt : lam' < lamStar := by rw [hlam'_def]; linarith
  have hlam'_hi : lam' ≤ lamMax := le_trans (le_of_lt hlam'_lt) hIcc.2
  have hgt_tau : τ < evalRisk I s w c lam' := eval_gt_of_lt_genInv hlam'_lo hlam'_hi hlam'_lt
  -- Difference evalRisk lam' - evalRisk lamStar sums only over r ∈ I with lam' < s r ≤ lamStar
  have hdiff : evalRisk I s w c lam' - evalRisk I s w c lamStar =
      ∑ r ∈ I.filter (fun r => lam' < s r ∧ s r ≤ lamStar), w r := by
    unfold evalRisk
    have hsub : (∑ r ∈ I, if lam' < s r then w r else 0) -
        (∑ r ∈ I, if lamStar < s r then w r else 0) =
        ∑ r ∈ I, if lam' < s r ∧ s r ≤ lamStar then w r else 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases h1 : lam' < s r <;> by_cases h2 : lamStar < s r
      · have hnot : ¬(s r ≤ lamStar) := not_le_of_gt h2
        simp [h1, h2, hnot]
      · have hle : s r ≤ lamStar := not_lt.mp h2
        simp [h1, h2, hle]
      · exfalso; exact h1 (lt_trans hlam'_lt h2)
      · simp [h1, h2]
    rw [Finset.sum_filter]
    linarith
  -- Any r ∈ I with lam' < s r ≤ lamStar must have s r = lamStar, so at most 1 such r exists
  have hcard : (I.filter (fun r => lam' < s r ∧ s r ≤ lamStar)).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun r₁ hr₁ r₂ hr₂ => ?_
    have h1 := Finset.mem_filter.mp hr₁
    have h2 := Finset.mem_filter.mp hr₂
    have heq1 : s r₁ = lamStar := by
      rcases eq_or_lt_of_le h1.2.2 with heq | hlt
      · exact heq
      · exfalso
        have hmemB : s r₁ ∈ breakpoints I s lamMin lamMax := by
          simp only [breakpoints, Finset.mem_union, Finset.mem_filter, Finset.mem_image]
          exact Or.inr ⟨⟨r₁, h1.1, rfl⟩, le_trans hlam'_lo (le_of_lt h1.2.1),
            le_trans h1.2.2 hIcc.2⟩
        have hle_prev : s r₁ ≤ bPrev :=
          Finset.le_max' B_lt (s r₁) (Finset.mem_filter.mpr ⟨hmemB, hlt⟩)
        rw [hlam'_def] at h1
        linarith [h1.2.1]
    have heq2 : s r₂ = lamStar := by
      rcases eq_or_lt_of_le h2.2.2 with heq | hlt
      · exact heq
      · exfalso
        have hmemB : s r₂ ∈ breakpoints I s lamMin lamMax := by
          simp only [breakpoints, Finset.mem_union, Finset.mem_filter, Finset.mem_image]
          exact Or.inr ⟨⟨r₂, h2.1, rfl⟩, le_trans hlam'_lo (le_of_lt h2.2.1),
            le_trans h2.2.2 hIcc.2⟩
        have hle_prev : s r₂ ≤ bPrev :=
          Finset.le_max' B_lt (s r₂) (Finset.mem_filter.mpr ⟨hmemB, hlt⟩)
        rw [hlam'_def] at h2
        linarith [h2.2.1]
    exact hinj r₁ h1.1 r₂ h2.1 (heq1.trans heq2.symm)
  have hsum_le : (∑ r ∈ I.filter (fun r => lam' < s r ∧ s r ≤ lamStar), w r) ≤ Wmax := by
    calc (∑ r ∈ I.filter (fun r => lam' < s r ∧ s r ≤ lamStar), w r)
        ≤ ∑ _r ∈ I.filter (fun r => lam' < s r ∧ s r ≤ lamStar), Wmax :=
          Finset.sum_le_sum fun r hr => hwmax r (Finset.mem_filter.mp hr).1
      _ = ((I.filter (fun r => lam' < s r ∧ s r ≤ lamStar)).card : ℝ) * Wmax := by
          simp [nsmul_eq_mul]
      _ ≤ 1 * Wmax := by
          have hcardR : ((I.filter (fun r => lam' < s r ∧ s r ≤ lamStar)).card : ℝ) ≤ 1 := by
            exact_mod_cast hcard
          exact mul_le_mul_of_nonneg_right hcardR hW
      _ = Wmax := one_mul Wmax
  linarith

/-- Borel measurability of `genInv` for measurable scores and weights (L2.7). -/
lemma genInv_measurable {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    (I : Finset ι) {s w : Ω → ι → ℝ} (c lamMin lamMax τ : ℝ) (hdom : lamMin ≤ lamMax)
    (hs : ∀ r : ι, @Measurable Ω ℝ _ borelReal (fun ω => s ω r))
    (hw : ∀ r : ι, @Measurable Ω ℝ _ borelReal (fun ω => w ω r)) :
    @Measurable Ω ℝ _ borelReal (fun ω => genInv I (s ω) (w ω) c lamMin lamMax τ) := by
  classical
  let := Fintype.ofFinite ι
  let : MeasurableSpace ℝ := borelReal
  -- Fixed finite candidate set Option (Option ι): none -> lamMin, some none -> lamMax,
  -- some (some r) -> clamped s ω r (if r ∈ I else lamMax)
  let cand : Option (Option ι) → Ω → ℝ
    | none => fun _ => lamMin
    | some none => fun _ => lamMax
    | some (some r) => fun ω => if r ∈ I then max lamMin (min lamMax (s ω r)) else lamMax
  have hcand_meas : ∀ q : Option (Option ι), Measurable (cand q) := by
    intro q
    cases q with
    | none => exact measurable_const
    | some q' =>
      cases q' with
      | none => exact measurable_const
      | some r =>
        by_cases hr : r ∈ I
        · simp only [cand, hr, ↓reduceIte]
          exact measurable_max_real measurable_const (measurable_min_real measurable_const (hs r))
        · simp only [cand, hr, ↓reduceIte]
          exact measurable_const
  let val : Option (Option ι) → Ω → ℝ := fun q ω =>
    if evalRisk I (s ω) (w ω) c (cand q ω) ≤ τ then cand q ω else lamMax
  have hval_meas : ∀ q : Option (Option ι), Measurable (val q) := by
    intro q
    have heval_meas : Measurable (fun ω => evalRisk I (s ω) (w ω) c (cand q ω)) := by
      unfold evalRisk
      refine measurable_add_real measurable_const (measurable_finset_sum_real I fun r _ => ?_)
      exact measurable_ite_real (measurableSet_lt_real (hcand_meas q) (hs r)) (hw r)
        measurable_const
    exact measurable_ite_real (measurableSet_le_real heval_meas measurable_const)
      (hcand_meas q) measurable_const
  have hne : (Finset.univ : Finset (Option (Option ι))).Nonempty := ⟨none, Finset.mem_univ none⟩
  have heq : (fun ω => genInv I (s ω) (w ω) c lamMin lamMax τ) =
      fun ω => (Finset.univ : Finset (Option (Option ι))).inf' hne (fun q => val q ω) := by
    ext ω
    apply le_antisymm
    · refine Finset.le_inf' hne _ fun q _ => ?_
      dsimp only [val]
      split_ifs with hle
      · have hqIcc : lamMin ≤ cand q ω ∧ cand q ω ≤ lamMax := by
          cases q with
          | none => exact ⟨le_rfl, hdom⟩
          | some q' =>
            cases q' with
            | none => exact ⟨hdom, le_rfl⟩
            | some r =>
              by_cases hr : r ∈ I
              · simp only [cand, hr, ↓reduceIte]
                exact ⟨le_max_left _ _, max_le hdom (min_le_left _ _)⟩
              · simp only [cand, hr, ↓reduceIte]
                exact ⟨hdom, le_rfl⟩
        exact genInv_le_of_eval_le hqIcc.1 hqIcc.2 hle
      · exact (genInv_mem_Icc I (s ω) (w ω) c hdom τ).2
    · -- Show genInv equals val q ω for some q
      set lamStar := genInv I (s ω) (w ω) c lamMin lamMax τ
      have hmem : lamStar ∈ feasibleBreakpoints I (s ω) (w ω) c lamMin lamMax τ :=
        Finset.min'_mem _ (feasibleBreakpoints_nonempty I (s ω) (w ω) c lamMin lamMax τ)
      simp only [feasibleBreakpoints, Finset.mem_union, Finset.mem_filter,
        Finset.mem_singleton] at hmem
      rcases hmem with ⟨hb, hle⟩ | heqMax
      · simp only [breakpoints, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_filter, Finset.mem_image] at hb
        rcases hb with (hmin | hmax) | ⟨⟨r, hr, hsr⟩, h1, h2⟩
        · have hle' : evalRisk I (s ω) (w ω) c lamMin ≤ τ := by rwa [← hmin]
          have hval_eq : val none ω = lamStar := by simp [val, cand, hle', hmin]
          rw [← hval_eq]
          exact Finset.inf'_le _ (Finset.mem_univ none)
        · have hval_eq : val (some none) ω = lamStar := by simp [val, cand, hmax]
          rw [← hval_eq]
          exact Finset.inf'_le _ (Finset.mem_univ (some none))
        · have hcand_eq : cand (some (some r)) ω = lamStar := by
            simp only [cand, hr, ↓reduceIte, hsr, min_eq_right h2, max_eq_right h1]
          have hle' : evalRisk I (s ω) (w ω) c (cand (some (some r)) ω) ≤ τ := by
            rwa [hcand_eq]
          have hval_eq : val (some (some r)) ω = lamStar := by
            dsimp only [val]; rw [ite_eq_left hle', hcand_eq]
          rw [← hval_eq]
          exact Finset.inf'_le _ (Finset.mem_univ (some (some r)))
      · have hval_eq : val (some none) ω = lamStar := by simp [val, cand, heqMax]
        rw [← hval_eq]
        exact Finset.inf'_le _ (Finset.mem_univ (some none))
  rw [heq]
  exact measurable_finset_inf'_real Finset.univ hne (fun q _ => hval_meas q)

end GeneralizedInverse

/-!
## Section 4: Theorem A (`OnePass-DAG-MultiRisk` on AND-DAGs, Tightness, Exact IFF Characterization,
## and Depth-1 Maximal-Source-Weight Refinement)
-/

section OnePassSection

/-- Canonical triggered loss `v * 1{act ∧ lam < s}` using `Classical.propDecidable` uniformly. -/
noncomputable def lossOf (act : Prop) (s lam v : ℝ) : ℝ :=
  @ite ℝ (act ∧ lam < s) (Classical.propDecidable _) v 0

/-- Canonical indicator `if p then x else 0` using `Classical.propDecidable`. -/
noncomputable def iteZero (p : Prop) (x : ℝ) : ℝ :=
  @ite ℝ p (Classical.propDecidable _) x 0

lemma finset_sum_div {ι : Type*} (s : Finset ι) (f : ι → ℝ) (c : ℝ) :
    (∑ i ∈ s, f i) / c = ∑ i ∈ s, f i / c := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

lemma iteZero_congr {p q : Prop} (h : p ↔ q) (x : ℝ) : iteZero p x = iteZero q x := by
  unfold iteZero
  by_cases hp : p
  · simp [hp, h.mp hp]
  · simp [hp, mt h.mpr hp]

lemma iteZero_le_of_le {p : Prop} {x y : ℝ} (hy : 0 ≤ y) (hx : p → x ≤ y) :
    iteZero p x ≤ y := by
  unfold iteZero
  by_cases hp : p
  · simp [hp, hx hp]
  · simp [hp, hy]

lemma lossOf_congr {a b : Prop} (hab : a ↔ b) (s lam v : ℝ) :
    lossOf a s lam v = lossOf b s lam v := by
  unfold lossOf
  by_cases ha : a
  · simp [ha, hab.mp ha]
  · simp [ha, mt hab.mpr ha]

lemma lossOf_nonneg {act : Prop} {s lam v : ℝ} (hv : 0 ≤ v) : 0 ≤ lossOf act s lam v := by
  unfold lossOf; split_ifs <;> linarith

lemma lossOf_le {act : Prop} {s lam v vmax : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ vmax) :
    lossOf act s lam v ≤ vmax := by
  unfold lossOf; split_ifs <;> linarith

lemma lossOf_mono {act₁ act₂ : Prop} {s lam₁ lam₂ v : ℝ} (hv : 0 ≤ v)
    (hact : act₁ → act₂) (hlam : lam₂ ≤ lam₁) :
    lossOf act₁ s lam₁ v ≤ lossOf act₂ s lam₂ v := by
  unfold lossOf
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; exact h2 ⟨hact h1.1, lt_of_le_of_lt hlam h1.2⟩
  · exact hv
  · exact le_rfl

lemma evalRisk_lossOf_eq {ι : Type*} (I : Finset ι) (act : ι → Prop) (s v : ι → ℝ)
    (c N lam : ℝ) :
    evalRisk I s (fun r => iteZero (act r) (v r / N)) c lam =
      c + (∑ r ∈ I, lossOf (act r) (s r) lam (v r)) / N := by
  unfold evalRisk iteZero lossOf
  rw [finset_sum_div]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases h1 : lam < s r <;> by_cases h2 : act r <;> simp [h1, h2]

/-- Conjunctive AND-reachability on a DAG `G`: all ancestors of `j` pass their thresholds. -/
def reachAND {m : ℕ} (G : DAG m) {ι : Type*} (S : ι → Fin m → ℝ) (i : ι) (lam : Fin m → ℝ)
    (j : Fin m) : Prop :=
  ∀ u ∈ G.anc j, S i u ≤ lam u

lemma reachAND_iff_recAND {m : ℕ} (G : DAG m) {ι : Type*} (S : ι → Fin m → ℝ)
    (i : ι) (lam : Fin m → ℝ) (j : Fin m) :
    reachAND G S i lam j ↔ ∀ u ∈ G.pa j, reachAND G S i lam u ∧ S i u ≤ lam u := by
  unfold reachAND
  rw [G.anc_eq j]
  constructor
  · intro h u hu
    refine ⟨fun w hw => h w (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, hu, hw⟩)),
      h u (Finset.mem_union_left _ hu)⟩
  · intro h w hw
    rw [Finset.mem_union, Finset.mem_biUnion] at hw
    rcases hw with hpa | ⟨u, hu, hwu⟩
    · exact (h w hpa).2
    · exact (h u hu).1 w hwu

lemma reachAND_mono {m : ℕ} (G : DAG m) {ι : Type*} {S : ι → Fin m → ℝ} {i : ι}
    {lam₁ lam₂ : Fin m → ℝ} {j : Fin m}
    (hle : ∀ u ∈ G.anc j, lam₁ u ≤ lam₂ u) :
    reachAND G S i lam₁ j → reachAND G S i lam₂ j :=
  fun h u hu => le_trans (h u hu) (hle u hu)

/-- Constraint loss on an AND-reachability DAG. -/
noncomputable def lossAND {m : ℕ} (G : DAG m) {ι : Type*} (S V : ι → Fin m → ℝ)
    (i : ι) (lam : Fin m → ℝ) (j : Fin m) : ℝ :=
  lossOf (reachAND G S i lam j) (S i j) (lam j) (V i j)

/-- `OnePass-DAG-MultiRisk` algorithm on index set `I` with scale `N` (uses exactly `m` thresholds,
    ZERO auxiliary levels, ZERO `δ`-shrinkage). -/
noncomputable def onePassAlg {m : ℕ} (G : DAG m) {ι : Type*} (I : Finset ι) (N : ℝ)
    (S V : ι → Fin m → ℝ) (lamMin lamMax Vmax β : Fin m → ℝ) (j : Fin m) : ℝ :=
  genInv I (fun r => S r j)
    (fun r => iteZero (∀ u : {u // u ∈ G.anc j},
      S r u.val ≤ onePassAlg G I N S V lamMin lamMax Vmax β u.val) (V r j / N))
    (Vmax j / N) (lamMin j) (lamMax j) (β j)
termination_by j.val
decreasing_by exact G.anc_lt u.property

lemma onePassAlg_eq {m : ℕ} (G : DAG m) {ι : Type*} (I : Finset ι) (N : ℝ)
    (S V : ι → Fin m → ℝ) (lamMin lamMax Vmax β : Fin m → ℝ) (j : Fin m) :
    onePassAlg G I N S V lamMin lamMax Vmax β j =
      genInv I (fun r => S r j)
        (fun r =>
          iteZero (reachAND G S r (onePassAlg G I N S V lamMin lamMax Vmax β) j) (V r j / N))
        (Vmax j / N) (lamMin j) (lamMax j) (β j) := by
  conv_lhs => rw [onePassAlg]
  congr 1; ext r
  exact iteZero_congr ⟨fun h u hu => h ⟨u, hu⟩, fun h (u : {u // u ∈ G.anc j}) =>
    h u.val u.property⟩ _

/-- Symmetric upper oracle `Γ_j(z)` for `OnePass`. -/
noncomputable def gammaOnePass {m n : ℕ} (G : DAG m)
    (S V : Fin (n + 1) → Fin m → ℝ) (lamMin lamMax Vmax β : Fin m → ℝ) (j : Fin m) : ℝ :=
  genInv Finset.univ (fun r => S r j)
    (fun r => iteZero (∀ u : {u // u ∈ G.anc j},
      S r u.val ≤ gammaOnePass G S V lamMin lamMax Vmax β u.val) (V r j / ((n : ℝ) + 1)))
    0 (lamMin j) (lamMax j) (β j - Vmax j / ((n : ℝ) + 1))
termination_by j.val
decreasing_by exact G.anc_lt u.property

lemma gammaOnePass_eq {m n : ℕ} (G : DAG m)
    (S V : Fin (n + 1) → Fin m → ℝ) (lamMin lamMax Vmax β : Fin m → ℝ) (j : Fin m) :
    gammaOnePass G S V lamMin lamMax Vmax β j =
      genInv Finset.univ (fun r => S r j)
        (fun r => iteZero (reachAND G S r (gammaOnePass G S V lamMin lamMax Vmax β) j)
          (V r j / ((n : ℝ) + 1)))
        0 (lamMin j) (lamMax j) (β j - Vmax j / ((n : ℝ) + 1)) := by
  conv_lhs => rw [gammaOnePass]
  congr 1; ext r
  exact iteZero_congr ⟨fun h u hu => h ⟨u, hu⟩, fun h (u : {u // u ∈ G.anc j}) =>
    h u.val u.property⟩ _

/-- Symmetric dominating threshold `Γ̃_j(z)` evaluated at budget `β_j` using ancestors `Γ`. -/
noncomputable def gammaTildeOnePass {m n : ℕ} (G : DAG m)
    (S V : Fin (n + 1) → Fin m → ℝ) (lamMin lamMax Vmax β : Fin m → ℝ) (j : Fin m) : ℝ :=
  genInv Finset.univ (fun r => S r j)
    (fun r => iteZero (reachAND G S r (gammaOnePass G S V lamMin lamMax Vmax β) j)
      (V r j / ((n : ℝ) + 1)))
    0 (lamMin j) (lamMax j) (β j)

/-- Closed lower symmetric oracle `Λ_j(z)` for `OnePass` tightness (Theorem A2). -/
noncomputable def lambdaLowerOnePass {m n : ℕ} (G : DAG m)
    (S V : Fin (n + 1) → Fin m → ℝ) (lamMin lamMax β : Fin m → ℝ) (j : Fin m) : ℝ :=
  genInv Finset.univ (fun r => S r j)
    (fun r => iteZero (∀ u : {u // u ∈ G.anc j},
      S r u.val ≤ lambdaLowerOnePass G S V lamMin lamMax β u.val) (V r j / ((n : ℝ) + 1)))
    0 (lamMin j) (lamMax j) (β j)
termination_by j.val
decreasing_by exact G.anc_lt u.property

lemma lambdaLowerOnePass_eq {m n : ℕ} (G : DAG m)
    (S V : Fin (n + 1) → Fin m → ℝ) (lamMin lamMax β : Fin m → ℝ) (j : Fin m) :
    lambdaLowerOnePass G S V lamMin lamMax β j =
      genInv Finset.univ (fun r => S r j)
        (fun r => iteZero (reachAND G S r (lambdaLowerOnePass G S V lamMin lamMax β) j)
          (V r j / ((n : ℝ) + 1)))
        0 (lamMin j) (lamMax j) (β j) := by
  conv_lhs => rw [lambdaLowerOnePass]
  congr 1; ext r
  exact iteZero_congr ⟨fun h u hu => h ⟨u, hu⟩, fun h (u : {u // u ∈ G.anc j}) =>
    h u.val u.property⟩ _


end OnePassSection
end SolveAll.GraphStructuredMultipleRiskControl

end

end Papers.multirisk_dag
