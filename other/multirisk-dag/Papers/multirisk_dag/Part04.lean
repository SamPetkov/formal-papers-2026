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

public import Papers.multirisk_dag.Part03

/-!
# Graph-Structured Multiple Risk Control via Iterative Score Thresholding (Part 4)

Part 4 of 10 of the Lean 4 formalization of Hexagon `2612.01051v1`.
-/

namespace Papers.multirisk_dag

@[expose] public section

open scoped BigOperators
open Filter Topology
namespace SolveAll.GraphStructuredMultipleRiskControl
section OnePassSection

/-- **Theorem A3 (`onePass_iff_conjunctive`)**: Exact structural IFF characterization of
    `OnePass-DAG-MultiRisk` over recursive monotone Boolean gate families `Φ`.
    Universal finite-sample control holds iff every expanded ancestor function `Ψ_j` is conjunctive
    (avoiding the transitive-triangle pitfall of checking local gates `phi_j`). -/
theorem onePass_iff_conjunctive {m : ℕ} (G : DAG m) (Φ : RecMonotoneGate G) :
    (∀ (n : ℕ) (S V : Fin (n + 1) → Fin m → ℝ) (lamMin lamMax Vmax β : Fin m → ℝ),
      (∀ j, lamMin j ≤ lamMax j) → (∀ i j, S i j ≤ lamMax j) →
      (∀ i j, 0 ≤ V i j) → (∀ i j, V i j ≤ Vmax j) → (∀ j, 0 ≤ β j) →
      ∀ j : Fin m,
        (∑ i : Fin (n + 1),
          lossOf (recReach G Φ S i
            (onePassRecAlg G Φ (Finset.univ.erase i) ((n : ℝ) + 1) S V lamMin lamMax Vmax β) j)
            (S i j)
            (onePassRecAlg G Φ (Finset.univ.erase i) ((n : ℝ) + 1) S V lamMin lamMax Vmax β j)
            (V i j)) / ((n : ℝ) + 1) ≤ β j) ↔
    (∀ j : Fin m, IsConjunctiveNode G Φ j) := by
  classical
  constructor
  -- (→) If some node is non-conjunctive, embed the 3-point OR V-graph witness at the minimal such
  -- node
  · intro huniv
    by_contra hnot
    push Not at hnot
    set badNodes : Finset (Fin m) := Finset.univ.filter (fun j => ¬IsConjunctiveNode G Φ j)
    have hbad_ne : badNodes.Nonempty := by
      obtain ⟨j, hj⟩ := hnot
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    set jStar := badNodes.min' hbad_ne
    have hjStar_not : ¬IsConjunctiveNode G Φ jStar :=
      (Finset.mem_filter.mp (Finset.min'_mem badNodes hbad_ne)).2
    have hlt_conj : ∀ u : Fin m, u < jStar → IsConjunctiveNode G Φ u := by
      intro u hu
      by_contra hnu
      have hmem : u ∈ badNodes := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hnu⟩
      exact not_lt_of_ge (Finset.min'_le badNodes u hmem) hu
    -- Every inclusion-maximal false subset F ⊆ anc jStar must omit ≥ 2 elements (else jStar is
    -- conjunctive)
    let indF : Finset (Fin m) → Fin m → Bool := fun F w => decide (w ∈ F)
    let FalseSets := (G.anc jStar).powerset.filter (fun F => evalRecBool G Φ jStar (indF F) = false)
    have hExistsMaxF : ∃ F ∈ FalseSets,
        (∀ F' ∈ FalseSets, F ⊆ F' → F' = F) ∧
        ∃ a₁ ∈ G.anc jStar \ F, ∃ a₂ ∈ G.anc jStar \ F, a₁ ≠ a₂ := by
      by_contra hAllOne
      push Not at hAllOne
      -- Define Q = {v ∈ anc jStar | evalRecBool jStar (anc jStar \ {v}) = false}; prove jStar is
      -- conjunctive
      set Q := (G.anc jStar).filter (fun v =>
        evalRecBool G Φ jStar (indF ((G.anc jStar).erase v)) = false)
      apply hjStar_not
      refine ⟨Q, Finset.filter_subset _ _, fun x => ?_⟩
      constructor
      · intro htrue v hv
        have hv_anc : v ∈ G.anc jStar := (Finset.mem_filter.mp hv).1
        have hv_false : evalRecBool G Φ jStar (indF ((G.anc jStar).erase v)) = false :=
          (Finset.mem_filter.mp hv).2
        by_contra hxv
        have hxv_f : x v = false := Bool.eq_false_iff.mpr hxv
        have hmono := evalRecBool_mono G Φ jStar (x := x) (y := indF ((G.anc jStar).erase v))
          (fun w hw hxw => by
            dsimp only [indF]
            rw [decide_eq_true_eq, Finset.mem_erase]
            refine ⟨fun hEq => ?_, hw⟩
            rw [hEq] at hxw; rw [hxv_f] at hxw; exact Bool.false_ne_true hxw) htrue
        rw [hv_false] at hmono
        exact Bool.false_ne_true hmono
      · intro hallQ
        by_contra hnot_true
        have hfalse : evalRecBool G Φ jStar x = false := Bool.eq_false_iff.mpr hnot_true
        set F₀ := (G.anc jStar).filter (fun w => x w = true)
        have hF₀_mem : F₀ ∈ FalseSets := by
          rw [Finset.mem_filter, Finset.mem_powerset]
          refine ⟨Finset.filter_subset _ _, ?_⟩
          rw [← hfalse]
          refine evalRecBool_local_anc G Φ jStar fun w hw => ?_
          dsimp only [indF, F₀]
          cases hxw : x w <;> simp [hw, hxw]
        set Ext := FalseSets.filter (fun F => F₀ ⊆ F)
        have hExt_ne : Ext.Nonempty := ⟨F₀, Finset.mem_filter.mpr ⟨hF₀_mem, Finset.Subset.refl _⟩⟩
        obtain ⟨F, hF_Ext, hF_maxcard⟩ := Finset.exists_max_image Ext Finset.card hExt_ne
        have hF_mem : F ∈ FalseSets := (Finset.mem_filter.mp hF_Ext).1
        have hF₀_sub : F₀ ⊆ F := (Finset.mem_filter.mp hF_Ext).2
        have hF_sub_anc : F ⊆ G.anc jStar := Finset.mem_powerset.mp (Finset.mem_filter.mp hF_mem).1
        have hF_max : ∀ F' ∈ FalseSets, F ⊆ F' → F' = F := by
          intro F' hF' hsub
          have hF'_Ext : F' ∈ Ext := Finset.mem_filter.mpr ⟨hF', Finset.Subset.trans hF₀_sub hsub⟩
          have hcard := hF_maxcard F' hF'_Ext
          exact (Finset.eq_of_subset_of_card_le hsub hcard).symm
        have hdiff_ne : (G.anc jStar \ F).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
          have hEq : F = G.anc jStar := Finset.Subset.antisymm hF_sub_anc hemp
          have hF_false := (Finset.mem_filter.mp hF_mem).2
          rw [hEq] at hF_false
          have hT : evalRecBool G Φ jStar (indF (G.anc jStar)) = true := by
            rw [← evalRecBool_all_true G Φ jStar]
            exact evalRecBool_local_anc G Φ jStar fun w hw => by simp [indF, hw]
          rw [hT] at hF_false
          exact Bool.noConfusion hF_false
        obtain ⟨v, hv_sdiff⟩ := hdiff_ne
        have hv_anc : v ∈ G.anc jStar := (Finset.mem_sdiff.mp hv_sdiff).1
        have hv_notF : v ∉ F := (Finset.mem_sdiff.mp hv_sdiff).2
        have hFeq : F = (G.anc jStar).erase v := by
          ext w
          simp only [Finset.mem_erase]
          constructor
          · intro hw
            exact ⟨fun hEq => hv_notF (hEq ▸ hw), hF_sub_anc hw⟩
          · rintro ⟨hne, hw_anc⟩
            by_contra hw_notF
            exact hne (hAllOne F hF_mem hF_max v hv_sdiff w (Finset.mem_sdiff.mpr ⟨hw_anc,
              hw_notF⟩)).symm
        have hv_Q : v ∈ Q := by
          rw [Finset.mem_filter]
          exact ⟨hv_anc, by rw [← hFeq]; exact (Finset.mem_filter.mp hF_mem).2⟩
        have hxv : x v = true := hallQ v hv_Q
        have hv_F₀ : v ∈ F₀ := Finset.mem_filter.mpr ⟨hv_anc, hxv⟩
        exact hv_notF (hF₀_sub hv_F₀)
    obtain ⟨F, hF_mem, hF_max, a₁, ha₁_sdiff, a₂, ha₂_sdiff, ha_ne⟩ := hExistsMaxF
    have hF_sub : F ⊆ G.anc jStar := Finset.mem_powerset.mp (Finset.mem_filter.mp hF_mem).1
    have hF_false : evalRecBool G Φ jStar (indF F) = false := (Finset.mem_filter.mp hF_mem).2
    have ha₁_anc : a₁ ∈ G.anc jStar := (Finset.mem_sdiff.mp ha₁_sdiff).1
    have ha₁_notF : a₁ ∉ F := (Finset.mem_sdiff.mp ha₁_sdiff).2
    have ha₂_anc : a₂ ∈ G.anc jStar := (Finset.mem_sdiff.mp ha₂_sdiff).1
    have ha₂_notF : a₂ ∉ F := (Finset.mem_sdiff.mp ha₂_sdiff).2
    have hF_ins_true : ∀ a ∈ G.anc jStar \ F,
        evalRecBool G Φ jStar (indF (insert a F)) = true := by
      intro a ha
      have ha_anc := (Finset.mem_sdiff.mp ha).1
      have ha_notF := (Finset.mem_sdiff.mp ha).2
      by_contra hnt
      have hf : evalRecBool G Φ jStar (indF (insert a F)) = false := Bool.eq_false_iff.mpr hnt
      have hmem : insert a F ∈ FalseSets := by
        rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.insert_subset_iff.mpr ⟨ha_anc, hF_sub⟩, hf⟩
      have heq := hF_max (insert a F) hmem (Finset.subset_insert a F)
      exact ha_notF (heq ▸ Finset.mem_insert_self a F)
    -- Show Q a₁ ⊆ F and Q a₂ ⊆ F
    obtain ⟨Q₁, hQ₁_sub, hQ₁_iff⟩ := hlt_conj a₁ (G.anc_lt ha₁_anc)
    obtain ⟨Q₂, hQ₂_sub, hQ₂_iff⟩ := hlt_conj a₂ (G.anc_lt ha₂_anc)
    have hQ_sub_F : ∀ (a : Fin m) (ha : a ∈ G.anc jStar \ F) (Q : Finset (Fin m)),
        Q ⊆ G.anc a → (∀ x, evalRecBool G Φ a x = true ↔ ∀ w ∈ Q, x w = true) → Q ⊆ F := by
      intro a ha Q hQsub hQiff w hw
      by_contra hw_notF
      have ha_notF := (Finset.mem_sdiff.mp ha).2
      have hinact : evalRecBool G Φ a (indF F) = false := by
        rw [Bool.eq_false_iff]
        intro htr
        have := (hQiff (indF F)).mp htr w hw
        simp [indF, hw_notF] at this
      have hflip := evalRecBool_flip_inactive G Φ (x := indF F) (x' := indF (insert a F))
        (u := a) (fun t ht => by simp [indF, ht]) hinact jStar
      rw [hF_ins_true a ha, hF_false] at hflip
      exact Bool.noConfusion hflip
    have hQ₁_F : Q₁ ⊆ F := hQ_sub_F a₁ ha₁_sdiff Q₁ hQ₁_sub hQ₁_iff
    have hQ₂_F : Q₂ ⊆ F := hQ_sub_F a₂ ha₂_sdiff Q₂ hQ₂_sub hQ₂_iff
    -- Embed the 3-point OR V-graph dataset into Fin 3 → Fin m → ℝ
    let s0 : Fin 3 → ℝ := ![1, 2, 3]
    let s1 : Fin 3 → ℝ := ![2, 1, 1]
    let s2 : Fin 3 → ℝ := ![2, 1, 2]
    let v0 : Fin 3 → ℝ := ![0, 1, 1]
    let v1 : Fin 3 → ℝ := ![1, 1, 1]
    let v2 : Fin 3 → ℝ := ![1, 1, 1]
    let S : Fin 3 → Fin m → ℝ := fun r u =>
      if u = a₁ then s0 r
      else if u = a₂ then s1 r
      else if u = jStar then s2 r
      else if u ∈ F then 0
      else 3
    let V : Fin 3 → Fin m → ℝ := fun r u =>
      if u = a₁ then v0 r
      else if u = a₂ then v1 r
      else if u = jStar then v2 r
      else 0
    let lamMin : Fin m → ℝ := fun _ => 0
    let lamMax : Fin m → ℝ := fun _ => 3
    let Vmax : Fin m → ℝ := fun u =>
      if u = a₁ ∨ u = a₂ ∨ u = jStar then 1 else 0
    let β : Fin m → ℝ := fun u =>
      if u = a₁ ∨ u = a₂ ∨ u = jStar then 2 / 3 else 0
    have ha₁_ne_j : a₁ ≠ jStar := ne_of_lt (G.anc_lt ha₁_anc)
    have ha₂_ne_j : a₂ ≠ jStar := ne_of_lt (G.anc_lt ha₂_anc)
    have hdom : ∀ u, lamMin u ≤ lamMax u := fun _ => by norm_num [lamMin, lamMax]
    have hSmax : ∀ r u, S r u ≤ lamMax u := by
      intro r u; dsimp only [S, lamMax]
      split_ifs <;> fin_cases r <;> norm_num [s0, s1, s2]
    have hV0 : ∀ r u, 0 ≤ V r u := by
      intro r u; dsimp only [V]
      split_ifs <;> fin_cases r <;> norm_num [v0, v1, v2]
    have hVmax : ∀ r u, V r u ≤ Vmax u := by
      intro r u; dsimp only [V, Vmax]
      split_ifs <;> first | tauto | (fin_cases r <;> norm_num [v0, v1, v2])
    have hβ : ∀ u, 0 ≤ β u := fun u => by dsimp only [β]; split_ifs <;> norm_num
    -- Evaluate onePassRecAlg on each node
    let lamHat : Fin 3 → Fin m → ℝ := fun i =>
      onePassRecAlg G Φ (Finset.univ.erase i) 3 S V lamMin lamMax Vmax β
    have hother_zero : ∀ i u, u ≠ a₁ → u ≠ a₂ → u ≠ jStar → lamHat i u = 0 := by
      intro i u h1 h2 h3
      dsimp only [lamHat]
      rw [onePassRecAlg_eq]
      apply le_antisymm
      · refine genInv_le_of_eval_le (by norm_num [lamMin]) (by norm_num [lamMax]) ?_
        have hVeq : ∀ r, V r u = 0 := fun r => by simp [V, h1, h2, h3]
        have hVmeq : Vmax u = 0 := by simp [Vmax, h1, h2, h3]
        have hβeq : β u = 0 := by simp [β, h1, h2, h3]
        simp [evalRisk, iteZero, hVeq, hVmeq, hβeq]
      · exact (genInv_mem_Icc _ _ _ _ (hdom u) _).1
    have hpass_F : ∀ i r w, w ∈ F → S r w ≤ lamHat i w := by
      intro i r w hw
      have h1 : w ≠ a₁ := fun h => ha₁_notF (h ▸ hw)
      have h2 : w ≠ a₂ := fun h => ha₂_notF (h ▸ hw)
      have h3 : w ≠ jStar := ne_of_lt (G.anc_lt (hF_sub hw))
      rw [hother_zero i w h1 h2 h3]
      simp [S, h1, h2, h3, hw]
    have hfail_out : ∀ i r w, w ∉ F → w ≠ a₁ → w ≠ a₂ → w ≠ jStar → ¬(S r w ≤ lamHat i w) := by
      intro i r w hw h1 h2 h3
      rw [hother_zero i w h1 h2 h3]
      simp [S, h1, h2, h3, hw]
    have hR_a₁ : ∀ i r, recReach G Φ S r (lamHat i) a₁ := by
      intro i r; unfold recReach
      rw [hQ₁_iff]
      intro w hw; simp [hpass_F i r w (hQ₁_F hw)]
    have hR_a₂ : ∀ i r, recReach G Φ S r (lamHat i) a₂ := by
      intro i r; unfold recReach
      rw [hQ₂_iff]
      intro w hw; simp [hpass_F i r w (hQ₂_F hw)]
    have hlam_a₁ : ∀ i, lamHat i a₁ =
        genInv (Finset.univ.erase i) s0 (fun r => v0 r / 3) (1 / 3) 0 3 (2 / 3) := by
      intro i; dsimp only [lamHat]; rw [onePassRecAlg_eq]
      have hS1 : (fun r => S r a₁) = s0 := by ext r; simp [S]
      have hW1 : (fun r => iteZero (recReach G Φ S r (lamHat i) a₁) (V r a₁ / 3)) =
          fun r => v0 r / 3 := by ext r; simp [iteZero, hR_a₁ i r, V]
      have hVm1 : Vmax a₁ = 1 := by simp [Vmax]
      have hβ1 : β a₁ = 2 / 3 := by simp [β]
      rw [hS1, hW1, hVm1, hβ1]
    have hlam_a₂ : ∀ i, lamHat i a₂ =
        genInv (Finset.univ.erase i) s1 (fun r => v1 r / 3) (1 / 3) 0 3 (2 / 3) := by
      intro i; dsimp only [lamHat]; rw [onePassRecAlg_eq]
      have hS2 : (fun r => S r a₂) = s1 := by ext r; simp [S, ha_ne.symm]
      have hW2 : (fun r => iteZero (recReach G Φ S r (lamHat i) a₂) (V r a₂ / 3)) =
          fun r => v1 r / 3 := by ext r; simp [iteZero, hR_a₂ i r, V, ha_ne.symm]
      have hVm2 : Vmax a₂ = 1 := by simp [Vmax]
      have hβ2 : β a₂ = 2 / 3 := by simp [β]
      rw [hS2, hW2, hVm2, hβ2]
    have hR_jStar : ∀ i r,
        recReach G Φ S r (lamHat i) jStar ↔ (s0 r ≤ lamHat i a₁ ∨ s1 r ≤ lamHat i a₂) := by
      intro i r
      unfold recReach
      set x : Fin m → Bool := fun u => @decide (S r u ≤ lamHat i u) (Classical.propDecidable _)
      have hF_true : ∀ w ∈ F, x w = true := fun w hw => by simp [x, hpass_F i r w hw]
      by_cases h1 : s0 r ≤ lamHat i a₁
      · have hxa₁ : x a₁ = true := by simp [x, S, h1]
        have htrue : evalRecBool G Φ jStar x = true := by
          refine evalRecBool_mono G Φ jStar (x := indF (insert a₁ F)) (y := x) (fun w _ hw => ?_)
            (hF_ins_true a₁ ha₁_sdiff)
          simp only [indF, decide_eq_true_eq, Finset.mem_insert] at hw
          rcases hw with rfl | hwF
          · exact hxa₁
          · exact hF_true w hwF
        simp [htrue, h1]
      · by_cases h2 : s1 r ≤ lamHat i a₂
        · have hxa₂ : x a₂ = true := by simp [x, S, ha_ne.symm, h2]
          have htrue : evalRecBool G Φ jStar x = true := by
            refine evalRecBool_mono G Φ jStar (x := indF (insert a₂ F)) (y := x) (fun w _ hw => ?_)
              (hF_ins_true a₂ ha₂_sdiff)
            simp only [indF, decide_eq_true_eq, Finset.mem_insert] at hw
            rcases hw with rfl | hwF
            · exact hxa₂
            · exact hF_true w hwF
          simp [htrue, h2]
        · have heqF : evalRecBool G Φ jStar x = evalRecBool G Φ jStar (indF F) := by
            refine evalRecBool_local_anc G Φ jStar fun w hw => ?_
            by_cases hwF : w ∈ F
            · simp [indF, hwF, hF_true w hwF]
            · by_cases hwa₁ : w = a₁
              · subst hwa₁; simp [x, S, h1, indF, ha₁_notF]
              · by_cases hwa₂ : w = a₂
                · subst hwa₂; simp [x, S, ha_ne.symm, h2, indF, ha₂_notF]
                · have hwj : w ≠ jStar := ne_of_lt (G.anc_lt hw)
                  simp [x, indF, hwF, hfail_out i r w hwF hwa₁ hwa₂ hwj]
          rw [heqF, hF_false]
          simp [h1, h2]
    have hlam_jStar : ∀ i, lamHat i jStar =
        genInv (Finset.univ.erase i) s2
          (fun r => iteZero (s0 r ≤ lamHat i a₁ ∨ s1 r ≤ lamHat i a₂) (v2 r / 3))
          (1 / 3) 0 3 (2 / 3) := by
      intro i; dsimp only [lamHat]; rw [onePassRecAlg_eq]
      have hSj : (fun r => S r jStar) = s2 := by ext r; simp [S, ha₁_ne_j.symm, ha₂_ne_j.symm]
      have hWj : (fun r => iteZero (recReach G Φ S r (lamHat i) jStar) (V r jStar / 3)) =
          fun r => iteZero (s0 r ≤ lamHat i a₁ ∨ s1 r ≤ lamHat i a₂) (v2 r / 3) := by
        ext r
        have hVj : V r jStar = v2 r := by simp [V, ha₁_ne_j.symm, ha₂_ne_j.symm]
        rw [hVj]
        exact iteZero_congr (hR_jStar i r) _
      have hVmj : Vmax jStar = 1 := by simp [Vmax]
      have hβj : β jStar = 2 / 3 := by simp [β]
      rw [hSj, hWj, hVmj, hβj]
    have hbound := huniv 2 S V lamMin lamMax Vmax β hdom hSmax hV0 hVmax hβ jStar
    have hviol := or_vgraph_3pt_violation
    have hβj : β jStar = 2 / 3 := by simp [β]
    have hsum_eq :
      (∑ i : Fin 3,
      lossOf (recReach G Φ S i (lamHat i) jStar) (S i jStar) (lamHat i jStar) (V i jStar)) =
        ∑ i : Fin 3, lossOf
          (s0 i ≤ genInv (Finset.univ.erase i) s0 (fun r => v0 r / 3) (1 / 3) 0 3 (2 / 3) ∨
           s1 i ≤ genInv (Finset.univ.erase i) s1 (fun r => v1 r / 3) (1 / 3) 0 3 (2 / 3))
          (s2 i)
          (genInv (Finset.univ.erase i) s2
            (fun r => iteZero
              (s0 r ≤ genInv (Finset.univ.erase i) s0 (fun r => v0 r / 3) (1 / 3) 0 3 (2 / 3) ∨
               s1 r ≤ genInv (Finset.univ.erase i) s1 (fun r => v1 r / 3) (1 / 3) 0 3 (2 / 3))
              (v2 r / 3)) (1 / 3) 0 3 (2 / 3))
          (v2 i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hSj : S i jStar = s2 i := by simp [S, ha₁_ne_j.symm, ha₂_ne_j.symm]
      have hVj : V i jStar = v2 i := by simp [V, ha₁_ne_j.symm, ha₂_ne_j.symm]
      have hR' : recReach G Φ S i (lamHat i) jStar ↔
          (s0 i ≤ genInv (Finset.univ.erase i) s0 (fun r => v0 r / 3) (1 / 3) 0 3 (2 / 3) ∨
           s1 i ≤ genInv (Finset.univ.erase i) s1 (fun r => v1 r / 3) (1 / 3) 0 3 (2 / 3)) := by
        rw [hR_jStar i i, hlam_a₁ i, hlam_a₂ i]
      have hlj : lamHat i jStar =
          genInv (Finset.univ.erase i) s2
            (fun r => iteZero
              (s0 r ≤ genInv (Finset.univ.erase i) s0 (fun r => v0 r / 3) (1 / 3) 0 3 (2 / 3) ∨
               s1 r ≤ genInv (Finset.univ.erase i) s1 (fun r => v1 r / 3) (1 / 3) 0 3 (2 / 3))
              (v2 r / 3)) (1 / 3) 0 3 (2 / 3) := by
        rw [hlam_jStar i]
        simp_rw [hlam_a₁ i, hlam_a₂ i]
      rw [hSj, hVj, hlj]
      exact lossOf_congr hR' _ _ _
    have hcast3 : ((2 : ℕ) : ℝ) + 1 = 3 := by norm_num
    rw [hcast3, hβj] at hbound
    change (∑ i : Fin 3,
      lossOf (recReach G Φ S i (lamHat i) jStar) (S i jStar) (lamHat i jStar) (V i jStar)) /
        3 ≤ 2 / 3 at hbound
    rw [hsum_eq] at hbound
    linarith
  · -- (←) Every Ψ_j is conjunctive with Q j ⊆ anc j; prove Q is transitively closed & apply Thm A1!
    intro hconj n S V lamMin lamMax Vmax β hdom hSmax hV0 hVmax hβ j
    choose Q hQsub hQiff using hconj
    have hQtrans : ∀ j u, u ∈ Q j → Q u ⊆ Q j := by
      intro j u hu w hw
      by_contra hw_not
      let x : Fin m → Bool := fun t => decide (t ∈ Q j)
      let x' : Fin m → Bool := fun t => if t = u then false else x t
      have hinact : evalRecBool G Φ u x = false := by
        rw [Bool.eq_false_iff]
        intro htr
        have := (hQiff u x).mp htr w hw
        simp [x, hw_not] at this
      have hflip := evalRecBool_flip_inactive G Φ (x := x) (x' := x') (u := u)
        (fun t ht => by simp [x', ht]) hinact j
      have htrue_x : evalRecBool G Φ j x = true := (hQiff j x).mpr (fun t ht => by simp [x, ht])
      rw [htrue_x] at hflip
      have hxu' := (hQiff j x').mp hflip u hu
      simp [x'] at hxu'
    let G' : DAG m := ⟨Q, fun j u hu => G.anc_lt (hQsub j hu)⟩
    have hG'anc : ∀ j, G'.anc j = Q j := by
      intro j
      induction j using WellFoundedLT.induction with
      | ind j ih =>
        rw [G'.anc_eq j]
        ext w
        simp only [G', Finset.mem_union, Finset.mem_biUnion]
        constructor
        · rintro (hw | ⟨u, hu, hwu⟩)
          · exact hw
          · rw [ih u (G.anc_lt (hQsub j hu))] at hwu
            exact hQtrans j u hu hwu
        · intro hw; exact Or.inl hw
    have hreach_eq : ∀ (i : Fin (n + 1)) (lam : Fin m → ℝ) (k : Fin m),
        recReach G Φ S i lam k ↔ reachAND G' S i lam k := by
      intro i lam k
      unfold recReach reachAND
      rw [hQiff k, hG'anc k]
      exact forall₂_congr fun u _ => by simp
    have halg_eq : ∀ i k,
        onePassRecAlg G Φ (Finset.univ.erase i) ((n : ℝ) + 1) S V lamMin lamMax Vmax β k =
        onePassAlg G' (Finset.univ.erase i) ((n : ℝ) + 1) S V lamMin lamMax Vmax β k := by
      intro i k
      induction k using WellFoundedLT.induction with
      | ind k ih =>
        rw [onePassRecAlg_eq, onePassAlg_eq]
        congr 1; ext r
        have hiff : recReach G Φ S r
            (onePassRecAlg G Φ (Finset.univ.erase i) ((n : ℝ) + 1) S V lamMin lamMax Vmax β) k ↔
            reachAND G' S r
            (onePassAlg G' (Finset.univ.erase i) ((n : ℝ) + 1) S V lamMin lamMax Vmax β) k := by
          rw [hreach_eq r]
          unfold reachAND
          exact forall₂_congr fun u hu => by rw [ih u (G'.anc_lt hu)]
        exact iteZero_congr hiff _
    have hsum_eq : (∑ i : Fin (n + 1),
        lossOf (recReach G Φ S i
          (onePassRecAlg G Φ (Finset.univ.erase i) ((n : ℝ) + 1) S V lamMin lamMax Vmax β) j)
          (S i j)
          (onePassRecAlg G Φ (Finset.univ.erase i) ((n : ℝ) + 1) S V lamMin lamMax Vmax β j)
          (V i j)) =
        ∑ i : Fin (n + 1),
          lossAND G' S V i (onePassAlg G' (Finset.univ.erase i) ((n : ℝ) +
            1) S V lamMin lamMax Vmax β) j := by
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold lossAND
      have hfun : onePassRecAlg G Φ (Finset.univ.erase i) ((n : ℝ) + 1) S V lamMin lamMax Vmax β =
          onePassAlg G' (Finset.univ.erase i) ((n : ℝ) + 1) S V lamMin lamMax Vmax β :=
        funext (halg_eq i)
      rw [hfun]
      exact lossOf_congr (hreach_eq i _ j) _ _ _
    rw [hsum_eq]
    exact onePass_loo_risk_le G' hdom hSmax hV0 hVmax hβ j

/-- **Theorem A4 (`onePass_depth1_const_source_weight`)**: On ANY depth-1 monotone DAG (OR, k-of-d,
    arbitrary monotone `Φ`), if every source node `u` (`pa u = ∅`) has maximal weights
    `V i u = Vmax u` for all `i`, then `OnePass` STILL guarantees exact finite-sample risk
    control! -/
theorem onePass_depth1_const_source_weight {m n : ℕ} (G : DAG m) (Φ : RecMonotoneGate G)
    {S V : Fin (n + 1) → Fin m → ℝ} {lamMin lamMax Vmax β : Fin m → ℝ}
    (hD1 : G.graphDepth ≤ 1)
    (hdom : ∀ j, lamMin j ≤ lamMax j)
    (hSmax : ∀ i j, S i j ≤ lamMax j)
    (hV0 : ∀ i j, 0 ≤ V i j) (hVmax : ∀ i j, V i j ≤ Vmax j)
    (hβ : ∀ j, 0 ≤ β j)
    (hsrc : ∀ u : Fin m, G.pa u = ∅ → ∀ i : Fin (n + 1), V i u = Vmax u) (j : Fin m) :
    (∑ i : Fin (n + 1),
      lossOf (recReach G Φ S i
        (onePassRecAlg G Φ (Finset.univ.erase i) ((n : ℝ) + 1) S V lamMin lamMax Vmax β) j)
        (S i j)
        (onePassRecAlg G Φ (Finset.univ.erase i) ((n : ℝ) + 1) S V lamMin lamMax Vmax β j)
        (V i j)) / ((n : ℝ) + 1) ≤ β j := by
  have hNpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let lamHat : Fin (n + 1) → Fin m → ℝ := fun i =>
    onePassRecAlg G Φ (Finset.univ.erase i) ((n : ℝ) + 1) S V lamMin lamMax Vmax β
  let Λsrc : Fin m → ℝ := fun u =>
    genInv Finset.univ (fun r => S r u) (fun r =>
      V r u / ((n : ℝ) + 1)) 0 (lamMin u) (lamMax u) (β u)
  -- For any source u (pa u = ∅): (1) Λsrc u ≤ lamHat i u, and (2) S i u ≤ lamHat i u ↔ S i u ≤
  -- Λsrc u
  have hsrc_le : ∀ u : Fin m, G.pa u = ∅ → ∀ i, Λsrc u ≤ lamHat i u := by
    intro u hu i
    dsimp only [Λsrc, lamHat]
    rw [onePassRecAlg_eq]
    have hRtrue : ∀ r, recReach G Φ S r (lamHat i) u := fun r => by
      unfold recReach; rw [evalRecBool_eq, ite_eq_left hu]
    refine genInv_mono (hdom u) fun lam _ _ => ?_
    have h1 : evalRisk Finset.univ (fun r => S r u) (fun r => V r u / ((n : ℝ) + 1)) 0 lam =
        (∑ r : Fin (n + 1), if lam < S r u then V r u else 0) / ((n : ℝ) + 1) := by
      unfold evalRisk; rw [zero_add, finset_sum_div]
      refine Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
    have h2 : evalRisk (Finset.univ.erase i) (fun r => S r u)
        (fun r => iteZero (recReach G Φ S r (lamHat i) u) (V r u / ((n : ℝ) + 1)))
        (Vmax u / ((n : ℝ) + 1)) lam =
        Vmax u / ((n : ℝ) + 1) +
        (∑ r ∈ Finset.univ.erase i, if lam < S r u then V r u else 0) / ((n : ℝ) + 1) := by
      unfold evalRisk iteZero; congr 1; rw [finset_sum_div]
      refine Finset.sum_congr rfl fun r _ => by simp [hRtrue r]; split_ifs <;> simp
    rw [h1, h2]
    rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i), add_div]
    have hi : (if lam < S i u then V i u else 0) / ((n : ℝ) + 1) ≤ Vmax u / ((n : ℝ) + 1) := by
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hNpos)
      split_ifs
      · exact hVmax i u
      · exact le_trans (hV0 i u) (hVmax i u)
    linarith
  have hsrc_iff : ∀ u : Fin m, G.pa u = ∅ → ∀ i, S i u ≤ lamHat i u ↔ S i u ≤ Λsrc u := by
    intro u hu i
    constructor
    · intro hle
      by_contra hgt; push Not at hgt
      have hIcc := genInv_mem_Icc Finset.univ (fun r => S r u) (fun r => V r u / ((n : ℝ) + 1))
        0 (hdom u) (β u)
      have hlt_max : Λsrc u < lamMax u := lt_of_lt_of_le hgt (hSmax i u)
      have heval_sym :
        evalRisk Finset.univ (fun r => S r u) (fun r => V r u / ((n : ℝ) + 1)) 0 (Λsrc u) ≤ β u :=
        eval_genInv_le_of_lt_lamMax hlt_max
      have hRtrue : ∀ r, recReach G Φ S r (lamHat i) u := fun r => by
        unfold recReach; rw [evalRecBool_eq, ite_eq_left hu]
      have heval_plus : evalRisk (Finset.univ.erase i) (fun r => S r u)
          (fun r => iteZero (recReach G Φ S r (lamHat i) u) (V r u / ((n : ℝ) + 1)))
          (Vmax u / ((n : ℝ) + 1)) (Λsrc u) ≤ β u := by
        have hEq : evalRisk (Finset.univ.erase i) (fun r => S r u)
            (fun r => iteZero (recReach G Φ S r (lamHat i) u) (V r u / ((n : ℝ) + 1)))
            (Vmax u / ((n : ℝ) + 1)) (Λsrc u) =
            evalRisk Finset.univ (fun r => S r u) (fun r => V r u / ((n : ℝ) + 1)) 0 (Λsrc u) := by
          unfold evalRisk iteZero
          rw [zero_add, ← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i)]
          have hterm_i : (if Λsrc u < S i u then V i u / ((n : ℝ) + 1) else 0) =
            Vmax u / ((n : ℝ) + 1) := by
            rw [ite_eq_left hgt, hsrc u hu i]
          rw [hterm_i]
          have hsum_eq : (∑ r ∈ Finset.univ.erase i,
              if Λsrc u <
                S r u then @ite ℝ (recReach G Φ S r (lamHat i) u) (Classical.propDecidable _)
                (V r u / ((n : ℝ) + 1)) 0 else 0) =
              ∑ r ∈ Finset.univ.erase i, if Λsrc u < S r u then V r u / ((n : ℝ) + 1) else 0 :=
            Finset.sum_congr rfl fun r _ => by simp [hRtrue r]
          rw [hsum_eq]; ring
        linarith
      have hhat_le : lamHat i u ≤ Λsrc u := by
        dsimp only [lamHat]; rw [onePassRecAlg_eq]
        exact genInv_le_of_eval_le hIcc.1 hIcc.2 heval_plus
      linarith
    · intro hle; exact le_trans hle (hsrc_le u hu i)
  -- Since graphDepth ≤ 1, every parent u ∈ pa j is a source (pa u = ∅)
  have hpa_src : ∀ u ∈ G.pa j, G.pa u = ∅ := by
    intro u hu
    have hdu : G.depth u + 1 ≤ G.depth j := G.depth_ge_succ_of_pa hu
    have hdj : G.depth j ≤ 1 := le_trans (G.depth_le_graphDepth j) hD1
    exact (G.depth_eq_zero_iff u).mp (by omega)
  have hR_i_iff : ∀ i, recReach G Φ S i (lamHat i) j ↔ recReach G Φ S i Λsrc j := by
    intro i; unfold recReach
    rw [evalRecBool_eq, evalRecBool_eq]
    split_ifs with hemp
    · rfl
    · suffices hEq :
        Φ.phi j (fun u =>
        evalRecBool G Φ u _ && @decide (S i u ≤ lamHat i u) (Classical.propDecidable _)) =
          Φ.phi j (fun u =>
            evalRecBool G Φ u _ && @decide (S i u ≤ Λsrc u) (Classical.propDecidable _)) by
        rw [hEq]
      refine Φ.local_pa j _ _ fun u hu => ?_
      have hpu := hpa_src u hu
      have h1 :
        evalRecBool G Φ u (fun w => @decide (S i w ≤ lamHat i w) (Classical.propDecidable _)) =
        true := by
        rw [evalRecBool_eq, ite_eq_left hpu]
      have h2 : evalRecBool G Φ u (fun w => @decide (S i w ≤ Λsrc w) (Classical.propDecidable _)) =
        true := by
        rw [evalRecBool_eq, ite_eq_left hpu]
      rw [h1, h2]
      simp [hsrc_iff u hpu i]
  have hR_r_imp : ∀ i r, recReach G Φ S r Λsrc j → recReach G Φ S r (lamHat i) j := by
    intro i r
    refine recReach_mono G Φ fun u hu => ?_
    have hdu : G.depth u + 1 ≤ G.depth j := G.depth_lt_of_anc hu
    have hdj : G.depth j ≤ 1 := le_trans (G.depth_le_graphDepth j) hD1
    exact hsrc_le u ((G.depth_eq_zero_iff u).mp (by omega)) i
  -- Symmetric oracle at j using Λsrc
  set Λj := genInv Finset.univ (fun r => S r j)
    (fun r =>
      iteZero (recReach G Φ S r Λsrc j) (V r j / ((n : ℝ) + 1))) 0 (lamMin j) (lamMax j) (β j)
  have hΛj_le : ∀ i, Λj ≤ lamHat i j := by
    intro i
    dsimp only [Λj, lamHat]
    rw [onePassRecAlg_eq]
    refine genInv_mono (hdom j) fun lam _ _ => ?_
    rw [evalRisk_lossOf_eq, evalRisk_lossOf_eq]
    rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i), add_div]
    have h1 : (∑ r ∈ Finset.univ.erase i, lossOf (recReach G Φ S r Λsrc j) (S r j) lam (V r j)) ≤
        ∑ r ∈ Finset.univ.erase i, lossOf (recReach G Φ S r (lamHat i) j) (S r j) lam (V r j) :=
      Finset.sum_le_sum fun r _ => lossOf_mono (hV0 r j) (hR_r_imp i r) le_rfl
    have h2 : lossOf (recReach G Φ S i Λsrc j) (S i j) lam (V i j) ≤ Vmax j :=
      lossOf_le (hV0 i j) (hVmax i j)
    have hd1 := div_le_div_of_nonneg_right h1 (le_of_lt hNpos)
    have hd2 := div_le_div_of_nonneg_right h2 (le_of_lt hNpos)
    linarith
  calc (∑ i : Fin (n + 1), lossOf (recReach G Φ S i (lamHat i) j) (S i j) (lamHat i j) (V i j)) /
        ((n : ℝ) + 1)
      ≤ (∑ i : Fin (n + 1), lossOf (recReach G Φ S i Λsrc j) (S i j) Λj (V i j)) / ((n : ℝ) + 1) :=
        by
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_) (le_of_lt hNpos)
        exact lossOf_mono (hV0 i j) (hR_i_iff i).mp (hΛj_le i)
    _ = evalRisk Finset.univ (fun r => S r j)
          (fun r => iteZero (recReach G Φ S r Λsrc j) (V r j / ((n : ℝ) + 1))) 0 Λj := by
        rw [evalRisk_lossOf_eq, zero_add]
    _ ≤ β j := by
        dsimp only [Λj]
        refine eval_genInv_le (hdom j) ?_
        rw [evalRisk_lossOf_eq, zero_add]
        have hz : ∀ r, lossOf (recReach G Φ S r Λsrc j) (S r j) (lamMax j) (V r j) = 0 := by
          intro r; unfold lossOf; simp [not_lt_of_ge (hSmax r j)]
        simp [hz, hβ j]

end OnePassSection

/-!
## Section 5: Theorems D & B (`Signed-DAG-MultiRisk` for Arbitrary Boolean/Signed DAGs,
## `MultiLevel-DAG-MultiRisk` for Arbitrary Monotone DAGs, & Repaired Fixed-Gap O(1/n) Tightness)
-/

section SignedAndMultiLevelSection

/-- A bimonotone ancestor-local activation `A j i lamPlus lamMinus` on a DAG `G`:
    depends only on ancestors `u ∈ anc j`, non-decreasing in `lamPlus`, non-increasing in
    `lamMinus`.
    Subsumes Classes I-IV (AND, OR, k-of-d, Direct-Parent, AND arbitrary signed/Boolean
    formulas). -/
structure BimonotoneActivation {m : ℕ} (G : DAG m) (ι : Type*) where
  /-- Activation region for node `j` and index `i`. -/
  actSet : Fin m → ι → Set ((Fin m → ℝ) × (Fin m → ℝ))
  local_anc : ∀ j i lamP₁ lamP₂ lamM₁ lamM₂,
    (∀ u ∈ G.anc j, lamP₁ u = lamP₂ u ∧ lamM₁ u = lamM₂ u) →
    ((lamP₁, lamM₁) ∈ actSet j i ↔ (lamP₂, lamM₂) ∈ actSet j i)
  bimono : ∀ j i lamP₁ lamP₂ lamM₁ lamM₂,
    (∀ u ∈ G.anc j, lamP₁ u ≤ lamP₂ u ∧ lamM₂ u ≤ lamM₁ u) →
    (lamP₁, lamM₁) ∈ actSet j i → (lamP₂, lamM₂) ∈ actSet j i

/-- Evaluation of a `BimonotoneActivation` at `(j, i, lamP, lamM)`. -/
abbrev BimonotoneActivation.act {m : ℕ} {G : DAG m} {ι : Type*}
    (A : BimonotoneActivation G ι) (j : Fin m) (i : ι) (lamP lamM : Fin m → ℝ) : Prop :=
  (lamP, lamM) ∈ A.actSet j i

/-- Explicit Boolean formula AST over parent literals `S_u ≤ lam_u` and recursive `R_u`
    (with `and`, `or`, `not`, `true`, `false`, capturing ALL Boolean gates incl. NAND/XOR). -/
inductive BoolFormula (m : ℕ) : Type
  | const (b : Bool) : BoolFormula m
  | passLit (u : Fin m) : BoolFormula m
  | reachLit (u : Fin m) : BoolFormula m
  | neg (f : BoolFormula m) : BoolFormula m
  | conj (f g : BoolFormula m) : BoolFormula m
  | disj (f g : BoolFormula m) : BoolFormula m

/-- Standard semantics of a `BoolFormula` at a single threshold vector `lam`. -/
def evalBoolFormula {m : ℕ} {ι : Type*} (S : ι → Fin m → ℝ) (i : ι)
    (R : Fin m → Prop) (lam : Fin m → ℝ) : BoolFormula m → Prop
  | .const b => b = true
  | .passLit u => S i u ≤ lam u
  | .reachLit u => R u
  | .neg f => ¬evalBoolFormula S i R lam f
  | .conj f g => evalBoolFormula S i R lam f ∧ evalBoolFormula S i R lam g
  | .disj f g => evalBoolFormula S i R lam f ∨ evalBoolFormula S i R lam g

/-- Bimonotone NNF splitting of an arbitrary `BoolFormula` (`pos = true` vs negated `pos = false`),
    swapping `(lamP, lamM)` across negations (L4.1). -/
def splitBoolFormula {m : ℕ} {ι : Type*} (S : ι → Fin m → ℝ) (i : ι)
    (R : (Fin m → ℝ) → (Fin m → ℝ) → Fin m → Prop) :
    BoolFormula m → (Fin m → ℝ) → (Fin m → ℝ) → Prop
  | .const b, _, _ => b = true
  | .passLit u, lamP, _ => S i u ≤ lamP u
  | .reachLit u, lamP, lamM => R lamP lamM u
  | .neg f, lamP, lamM => ¬splitBoolFormula S i R f lamM lamP
  | .conj f g, lamP, lamM => splitBoolFormula S i R f lamP lamM ∧ splitBoolFormula S i R g lamP lamM
  | .disj f g, lamP, lamM => splitBoolFormula S i R f lamP lamM ∨ splitBoolFormula S i R g lamP lamM

/-- **Lemma L4.1 (`nnf_bimonotone_split`)**: Every Boolean formula `f` splits into a bimonotone
    predicate matching `evalBoolFormula` identically on the diagonal `lamP = lamM = lam`. -/
lemma nnf_bimonotone_split {m : ℕ} {ι : Type*} (S : ι → Fin m → ℝ) (i : ι)
    (R : (Fin m → ℝ) → (Fin m → ℝ) → Fin m → Prop)
    (hRbimono : ∀ u lamP₁ lamP₂ lamM₁ lamM₂,
      (∀ w, lamP₁ w ≤ lamP₂ w ∧ lamM₂ w ≤ lamM₁ w) → R lamP₁ lamM₁ u → R lamP₂ lamM₂ u)
    (f : BoolFormula m) :
    (∀ lam, splitBoolFormula S i R f lam lam ↔ evalBoolFormula S i (R lam lam) lam f) ∧
    (∀ lamP₁ lamP₂ lamM₁ lamM₂, (∀ w, lamP₁ w ≤ lamP₂ w ∧ lamM₂ w ≤ lamM₁ w) →
      splitBoolFormula S i R f lamP₁ lamM₁ → splitBoolFormula S i R f lamP₂ lamM₂) := by
  induction f with
  | const b => exact ⟨fun _ => Iff.rfl, fun _ _ _ _ _ h => h⟩
  | passLit u =>
    exact ⟨fun _ => Iff.rfl, fun _ _ _ _ hle h => le_trans h (hle u).1⟩
  | reachLit u =>
    exact ⟨fun _ => Iff.rfl, fun _ _ _ _ hle h => hRbimono u _ _ _ _ hle h⟩
  | neg f ih =>
    refine ⟨fun lam => not_congr (ih.1 lam), fun lamP₁ lamP₂ lamM₁ lamM₂ hle hnot h2 => ?_⟩
    exact hnot (ih.2 lamM₂ lamM₁ lamP₂ lamP₁ (fun w => ⟨(hle w).2, (hle w).1⟩) h2)
  | conj f g ihf ihg =>
    refine ⟨fun lam => and_congr (ihf.1 lam) (ihg.1 lam),
      fun _ _ _ _ hle ⟨hf, hg⟩ => ⟨ihf.2 _ _ _ _ hle hf, ihg.2 _ _ _ _ hle hg⟩⟩
  | disj f g ihf ihg =>
    refine ⟨fun lam => or_congr (ihf.1 lam) (ihg.1 lam),
      fun _ _ _ _ hle h => h.elim (fun hf => Or.inl (ihf.2 _ _ _ _ hle hf))
        (fun hg => Or.inr (ihg.2 _ _ _ _ hle hg))⟩

/-- `Signed-DAG-MultiRisk` even table `λ̂_j^{(2k)}(I)` indexed by `k : ℤ` using the unified
    zero-offset formula with repaired shift `δ_j = Vmax j / N`. Output is `k = 1` (`λ̂_j^{(2)}`). -/
noncomputable def signedEvenAlg {m : ℕ} (G : DAG m) {ι : Type*} (I : Finset ι) (N : ℝ)
    (S V : ι → Fin m → ℝ) (A : BimonotoneActivation G ι)
    (lamMin lamMax Vmax β : Fin m → ℝ) (j : Fin m) (k : ℤ) : ℝ :=
  let lamPlus : Fin m → ℝ := fun u =>
    if hu : u < j then signedEvenAlg G I N S V A lamMin lamMax Vmax β u (k + 1) else lamMin u
  let lamMinus : Fin m → ℝ := fun u =>
    if hu : u < j then signedEvenAlg G I N S V A lamMin lamMax Vmax β u (1 - k) else lamMin u
  genInv I (fun r => S r j)
    (fun r => iteZero (A.act j r lamPlus lamMinus) (V r j / N))
    0 (lamMin j) (lamMax j) (β j - (k : ℝ) * (Vmax j / N))
termination_by j.val
decreasing_by all_goals exact hu

lemma signedEvenAlg_eq {m : ℕ} (G : DAG m) {ι : Type*} (I : Finset ι) (N : ℝ)
    (S V : ι → Fin m → ℝ) (A : BimonotoneActivation G ι)
    (lamMin lamMax Vmax β : Fin m → ℝ) (j : Fin m) (k : ℤ) :
    signedEvenAlg G I N S V A lamMin lamMax Vmax β j k =
      genInv I (fun r => S r j)
        (fun r => iteZero
          (A.act j r
            (fun u => signedEvenAlg G I N S V A lamMin lamMax Vmax β u (k + 1))
            (fun u => signedEvenAlg G I N S V A lamMin lamMax Vmax β u (1 - k)))
          (V r j / N))
        0 (lamMin j) (lamMax j) (β j - (k : ℝ) * (Vmax j / N)) := by
  conv_lhs => rw [signedEvenAlg]
  refine congrArg (fun w => genInv I (fun r => S r j) w 0 (lamMin j) (lamMax j)
    (β j - (k : ℝ) * (Vmax j / N))) (funext fun r => ?_)
  exact iteZero_congr (A.local_anc j r _ _ _ _ fun u hu =>
    ⟨by simp [G.anc_lt hu], by simp [G.anc_lt hu]⟩) _

/-- Symmetric odd oracle `Γ_j^{(2k-1)}(z)` for `Signed-DAG-MultiRisk` (indexed by `k : ℤ`). -/
noncomputable def symOddOracle {m n : ℕ} (G : DAG m)
    (S V : Fin (n + 1) → Fin m → ℝ) (A : BimonotoneActivation G (Fin (n + 1)))
    (lamMin lamMax Vmax β : Fin m → ℝ) (j : Fin m) (k : ℤ) : ℝ :=
  let lamPlus : Fin m → ℝ := fun u =>
    if hu : u < j then symOddOracle G S V A lamMin lamMax Vmax β u (k + 1) else lamMin u
  let lamMinus : Fin m → ℝ := fun u =>
    if hu : u < j then symOddOracle G S V A lamMin lamMax Vmax β u (2 - k) else lamMin u
  genInv Finset.univ (fun r => S r j)
    (fun r => iteZero (A.act j r lamPlus lamMinus) (V r j / ((n : ℝ) + 1)))
    0 (lamMin j) (lamMax j) (β j - ((k - 1 : ℤ) : ℝ) * (Vmax j / ((n : ℝ) + 1)))
termination_by j.val
decreasing_by all_goals exact hu

lemma symOddOracle_eq {m n : ℕ} (G : DAG m)
    (S V : Fin (n + 1) → Fin m → ℝ) (A : BimonotoneActivation G (Fin (n + 1)))
    (lamMin lamMax Vmax β : Fin m → ℝ) (j : Fin m) (k : ℤ) :
    symOddOracle G S V A lamMin lamMax Vmax β j k =
      genInv Finset.univ (fun r => S r j)
        (fun r => iteZero
          (A.act j r
            (fun u => symOddOracle G S V A lamMin lamMax Vmax β u (k + 1))
            (fun u => symOddOracle G S V A lamMin lamMax Vmax β u (2 - k)))
          (V r j / ((n : ℝ) + 1)))
        0 (lamMin j) (lamMax j) (β j - ((k - 1 : ℤ) : ℝ) * (Vmax j / ((n : ℝ) + 1))) := by
  conv_lhs => rw [symOddOracle]
  refine congrArg (fun w => genInv Finset.univ (fun r => S r j) w 0 (lamMin j) (lamMax j)
    (β j - ((k - 1 : ℤ) : ℝ) * (Vmax j / ((n : ℝ) + 1)))) (funext fun r => ?_)
  exact iteZero_congr (A.local_anc j r _ _ _ _ fun u hu =>
    ⟨by simp [G.anc_lt hu], by simp [G.anc_lt hu]⟩) _

/-- **Lemma L4.2 (`signed_sandwich`)**: Bimonotone interlacing sandwich for ALL `j : Fin m`,
    ALL `k : ℤ`, and ALL `i : Fin (n + 1)`:
    `Γ_j^{(2k-1)}(z) ≤ λ̂_j^{(2k)}(z_{-i}) ≤ Γ_j^{(2k+1)}(z)`. -/
lemma signed_sandwich {m n : ℕ} (G : DAG m)
    (S V : Fin (n + 1) → Fin m → ℝ) (A : BimonotoneActivation G (Fin (n + 1)))
    (lamMin lamMax Vmax β : Fin m → ℝ)
    (hdom : ∀ j, lamMin j ≤ lamMax j)
    (hV0 : ∀ i j, 0 ≤ V i j) (hVmax : ∀ i j, V i j ≤ Vmax j)
    (i : Fin (n + 1)) (j : Fin m) :
    ∀ k : ℤ,
      symOddOracle G S V A lamMin lamMax Vmax β j k ≤
        signedEvenAlg G (Finset.univ.erase i) ((n : ℝ) + 1) S V A lamMin lamMax Vmax β j k ∧
      signedEvenAlg G (Finset.univ.erase i) ((n : ℝ) + 1) S V A lamMin lamMax Vmax β j k ≤
        symOddOracle G S V A lamMin lamMax Vmax β j (k + 1) := by
  have hNpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    intro k
    have hact_left : ∀ r,
        A.act j r
          (fun u => symOddOracle G S V A lamMin lamMax Vmax β u (k + 1))
          (fun u => symOddOracle G S V A lamMin lamMax Vmax β u (2 - k)) →
        A.act j r
          (fun u =>
            signedEvenAlg G (Finset.univ.erase i) ((n : ℝ) + 1) S V A lamMin lamMax Vmax β u (k +
            1))
          (fun u =>
            signedEvenAlg G (Finset.univ.erase i) ((n : ℝ) +
            1) S V A lamMin lamMax Vmax β u (1 - k)) := by
      intro r
      refine A.bimono j r _ _ _ _ fun u hu => ?_
      have h1 := (ih u (G.anc_lt hu) (k + 1)).1
      have h2 := (ih u (G.anc_lt hu) (1 - k)).2
      have hk2 : (1 - k) + 1 = 2 - k := by omega
      rw [hk2] at h2
      exact ⟨h1, h2⟩
    have hact_right : ∀ r,
        A.act j r
          (fun u =>
            signedEvenAlg G (Finset.univ.erase i) ((n : ℝ) + 1) S V A lamMin lamMax Vmax β u (k +
            1))
          (fun u =>
            signedEvenAlg G (Finset.univ.erase i) ((n : ℝ) +
            1) S V A lamMin lamMax Vmax β u (1 - k)) →
        A.act j r
          (fun u => symOddOracle G S V A lamMin lamMax Vmax β u ((k + 1) + 1))
          (fun u => symOddOracle G S V A lamMin lamMax Vmax β u (2 - (k + 1))) := by
      intro r
      refine A.bimono j r _ _ _ _ fun u hu => ?_
      have h1 := (ih u (G.anc_lt hu) (k + 1)).2
      have h2 := (ih u (G.anc_lt hu) (1 - k)).1
      have hk2 : 2 - (k + 1) = 1 - k := by omega
      rw [hk2]
      exact ⟨h1, h2⟩
    constructor
    · -- Left: Γ^(2k-1) ≤ λ̂^(2k)
      rw [symOddOracle_eq, signedEvenAlg_eq]
      refine genInv_mono (hdom j) fun lam _ _ => ?_
      rw [evalRisk_lossOf_eq, evalRisk_lossOf_eq, zero_add, zero_add]
      rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i), add_div]
      have h1 : (∑ r ∈ Finset.univ.erase i, lossOf (A.act j r
            (fun u => symOddOracle G S V A lamMin lamMax Vmax β u (k + 1))
            (fun u => symOddOracle G S V A lamMin lamMax Vmax β u (2 - k))) (S r j) lam (V r j)) ≤
          ∑ r ∈ Finset.univ.erase i, lossOf (A.act j r
            (fun u =>
              signedEvenAlg G (Finset.univ.erase i) ((n : ℝ) + 1) S V A lamMin lamMax Vmax β u (k +
              1))
            (fun u =>
              signedEvenAlg G (Finset.univ.erase i) ((n : ℝ) +
              1) S V A lamMin lamMax Vmax β u (1 - k)))
            (S r j) lam (V r j) :=
        Finset.sum_le_sum fun r _ => lossOf_mono (hV0 r j) (hact_left r) le_rfl
      have h2 : lossOf (A.act j i
            (fun u => symOddOracle G S V A lamMin lamMax Vmax β u (k + 1))
            (fun u => symOddOracle G S V A lamMin lamMax Vmax β u (2 - k))) (S i j) lam (V i j) ≤
              Vmax j :=
        lossOf_le (hV0 i j) (hVmax i j)
      have hd1 := div_le_div_of_nonneg_right h1 (le_of_lt hNpos)
      have hd2 := div_le_div_of_nonneg_right h2 (le_of_lt hNpos)
      have hcast : ((k - 1 : ℤ) : ℝ) = (k : ℝ) - 1 := by push_cast; ring
      rw [hcast]
      linarith
    · -- Right: λ̂^(2k) ≤ Γ^(2k+1)
      rw [signedEvenAlg_eq, symOddOracle_eq]
      refine genInv_mono (hdom j) fun lam _ _ => ?_
      rw [evalRisk_lossOf_eq, evalRisk_lossOf_eq, zero_add, zero_add]
      have h1 : (∑ r ∈ Finset.univ.erase i, lossOf (A.act j r
            (fun u =>
              signedEvenAlg G (Finset.univ.erase i) ((n : ℝ) + 1) S V A lamMin lamMax Vmax β u (k +
              1))
            (fun u =>
              signedEvenAlg G (Finset.univ.erase i) ((n : ℝ) +
              1) S V A lamMin lamMax Vmax β u (1 - k)))
            (S r j) lam (V r j)) ≤
          ∑ r ∈ Finset.univ.erase i, lossOf (A.act j r
            (fun u => symOddOracle G S V A lamMin lamMax Vmax β u ((k + 1) + 1))
            (fun u =>
              symOddOracle G S V A lamMin lamMax Vmax β u (2 - (k + 1)))) (S r j) lam (V r j) :=
        Finset.sum_le_sum fun r _ => lossOf_mono (hV0 r j) (hact_right r) le_rfl
      have h2 : (∑ r ∈ Finset.univ.erase i, lossOf (A.act j r
            (fun u => symOddOracle G S V A lamMin lamMax Vmax β u ((k + 1) + 1))
            (fun u =>
              symOddOracle G S V A lamMin lamMax Vmax β u (2 - (k + 1)))) (S r j) lam (V r j)) +
          lossOf (A.act j i
            (fun u => symOddOracle G S V A lamMin lamMax Vmax β u ((k + 1) + 1))
            (fun u =>
              symOddOracle G S V A lamMin lamMax Vmax β u (2 - (k + 1)))) (S i j) lam (V i j) =
          ∑ r : Fin (n + 1), lossOf (A.act j r
            (fun u => symOddOracle G S V A lamMin lamMax Vmax β u ((k + 1) + 1))
            (fun u =>
              symOddOracle G S V A lamMin lamMax Vmax β u (2 - (k + 1)))) (S r j) lam (V r j) :=
        Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i)
      have h3 : 0 ≤ lossOf (A.act j i
            (fun u => symOddOracle G S V A lamMin lamMax Vmax β u ((k + 1) + 1))
            (fun u =>
              symOddOracle G S V A lamMin lamMax Vmax β u (2 - (k + 1)))) (S i j) lam (V i j) :=
        lossOf_nonneg (hV0 i j)
      have hsum : (∑ r ∈ Finset.univ.erase i, lossOf (A.act j r
            (fun u =>
              signedEvenAlg G (Finset.univ.erase i) ((n : ℝ) + 1) S V A lamMin lamMax Vmax β u (k +
              1))
            (fun u =>
              signedEvenAlg G (Finset.univ.erase i) ((n : ℝ) +
              1) S V A lamMin lamMax Vmax β u (1 - k)))
            (S r j) lam (V r j)) ≤
          ∑ r : Fin (n + 1), lossOf (A.act j r
            (fun u => symOddOracle G S V A lamMin lamMax Vmax β u ((k + 1) + 1))
            (fun u =>
              symOddOracle G S V A lamMin lamMax Vmax β u (2 - (k + 1)))) (S r j) lam (V r j) := by
              linarith
      have hd := div_le_div_of_nonneg_right hsum (le_of_lt hNpos)
      have hcast : (((k + 1) - 1 : ℤ) : ℝ) = (k : ℝ) := by push_cast; ring
      rw [hcast]
      linarith

/-- **Lemma L4.3 (`signed_table_truncation`)**: Computing output level `k = 1` reads only
    `k ∈ [1 - height u, 1 + height u]` (for signed DAGs, total `≤ m(2D + 1)`), and only
    `k ∈ [1, 1 + height u]` for monotone DAGs (total `≤ m(D + 1)`). -/
lemma signed_level_window_step {m : ℕ} (G : DAG m) {j u : Fin m} (hu : u ∈ G.anc j) {k : ℤ}
    (hlo : 1 - (G.height j : ℤ) ≤ k) (hhi : k ≤ 1 + (G.height j : ℤ)) :
    (1 - (G.height u : ℤ) ≤ k + 1 ∧ k + 1 ≤ 1 + (G.height u : ℤ)) ∧
    (1 - (G.height u : ℤ) ≤ 1 - k ∧ 1 - k ≤ 1 + (G.height u : ℤ)) := by
  have hh : (G.height j : ℤ) + 1 ≤ (G.height u : ℤ) := by exact_mod_cast G.height_gt_of_anc hu
  omega

/-- **Theorem D (`signed_loo_risk_le`)**: Exact finite-sample distribution-free LOO risk control
    for `Signed-DAG-MultiRisk` on ALL bimonotone / signed / arbitrary Boolean DAGs (Classes I-IV)
    with repaired shift `δ_j = Vmax j / (n + 1)`. -/
theorem signed_loo_risk_le {m n : ℕ} (G : DAG m)
    {S V : Fin (n + 1) → Fin m → ℝ} (A : BimonotoneActivation G (Fin (n + 1)))
    {lamMin lamMax Vmax β : Fin m → ℝ}
    (hdom : ∀ j, lamMin j ≤ lamMax j)
    (hSmax : ∀ i j, S i j ≤ lamMax j)
    (hV0 : ∀ i j, 0 ≤ V i j) (hVmax : ∀ i j, V i j ≤ Vmax j)
    (hβ : ∀ j, 0 ≤ β j) (j : Fin m) :
    (∑ i : Fin (n + 1),
      let lamHat := fun u =>
        signedEvenAlg G (Finset.univ.erase i) ((n : ℝ) + 1) S V A lamMin lamMax Vmax β u 1
      lossOf (A.act j i lamHat lamHat) (S i j) (lamHat j) (V i j)) / ((n : ℝ) + 1) ≤ β j := by
  have hNpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set Γ1 : Fin m → ℝ := fun u => symOddOracle G S V A lamMin lamMax Vmax β u 1
  set Γ2 : Fin m → ℝ := fun u => symOddOracle G S V A lamMin lamMax Vmax β u 2
  calc (∑ i : Fin (n + 1),
        let lamHat := fun u =>
          signedEvenAlg G (Finset.univ.erase i) ((n : ℝ) + 1) S V A lamMin lamMax Vmax β u 1
        lossOf (A.act j i lamHat lamHat) (S i j) (lamHat j) (V i j)) / ((n : ℝ) + 1)
      ≤ (∑ i : Fin (n + 1), lossOf (A.act j i Γ2 Γ1) (S i j) (Γ1 j) (V i j)) / ((n : ℝ) + 1) := by
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_) (le_of_lt hNpos)
        have hsw := signed_sandwich G S V A lamMin lamMax Vmax β hdom hV0 hVmax i
        refine lossOf_mono (hV0 i j) ?_ (hsw j 1).1
        refine A.bimono j i _ _ _ _ fun u _ => ⟨(hsw u 1).2, (hsw u 1).1⟩
    _ = evalRisk Finset.univ (fun r => S r j)
          (fun r => iteZero (A.act j r Γ2 Γ1) (V r j / ((n : ℝ) + 1))) 0 (Γ1 j) := by
        rw [evalRisk_lossOf_eq, zero_add]
    _ ≤ β j := by
        dsimp only [Γ1]
        rw [symOddOracle_eq]
        have hEq2 : (1 + 1 : ℤ) = 2 := rfl
        have hEq1 : (2 - 1 : ℤ) = 1 := rfl
        have hEq0 : ((1 - 1 : ℤ) : ℝ) * (Vmax j / ((n : ℝ) + 1)) = 0 := by norm_num
        simp only [hEq2, hEq1, hEq0, sub_zero]
        refine eval_genInv_le (hdom j) ?_
        rw [evalRisk_lossOf_eq, zero_add]
        have hz : ∀ r, lossOf (A.act j r Γ2 Γ1) (S r j) (lamMax j) (V r j) = 0 := by
          intro r; unfold lossOf; simp [not_lt_of_ge (hSmax r j)]
        have hsum0 : (∑ r : Fin (n + 1), lossOf (A.act j r Γ2 Γ1) (S r j) (lamMax j) (V r j)) =
          0 := by
          simp [hz]
        rw [hsum0, zero_div]
        exact hβ j

/-!
### Theorem B1: `MultiLevel-DAG-MultiRisk` on Arbitrary Monotone Parent-Gated DAGs (Classes I-III)
-/

/-- A monotone ancestor-local activation `A j i lam` on a DAG `G` (Classes I-III). -/
structure MonotoneActivation {m : ℕ} (G : DAG m) (ι : Type*) where
  /-- Activation region for node `j` and index `i`. -/
  actSet : Fin m → ι → Set (Fin m → ℝ)
  local_anc : ∀ j i lam₁ lam₂, (∀ u ∈ G.anc j, lam₁ u = lam₂ u) →
    (lam₁ ∈ actSet j i ↔ lam₂ ∈ actSet j i)
  mono : ∀ j i lam₁ lam₂, (∀ u ∈ G.anc j, lam₁ u ≤ lam₂ u) →
    lam₁ ∈ actSet j i → lam₂ ∈ actSet j i

/-- Evaluation of a `MonotoneActivation` at `(j, i, lam)`. -/
abbrev MonotoneActivation.act {m : ℕ} {G : DAG m} {ι : Type*}
    (A : MonotoneActivation G ι) (j : Fin m) (i : ι) (lam : Fin m → ℝ) : Prop :=
  lam ∈ A.actSet j i

/-- Lift a `MonotoneActivation` into `BimonotoneActivation` (ignoring `lamMinus`). -/
def MonotoneActivation.toBimonotone {m : ℕ} {G : DAG m} {ι : Type*}
    (A : MonotoneActivation G ι) : BimonotoneActivation G ι where
  actSet := fun j i => {p | A.act j i p.1}
  local_anc := fun j i _ _ _ _ h => A.local_anc j i _ _ fun u hu => (h u hu).1
  bimono := fun j i _ _ _ _ h => A.mono j i _ _ fun u hu => (h u hu).1

/-- `MultiLevel-DAG-MultiRisk` table `λ̂_j^{(2k)}` (specializes `signedEvenAlg` to monotone `A`;
    reads only `k ∈ {1, ..., height j + 1}`, total `≤ m(D + 1)` thresholds). -/
noncomputable def multiLevelAlg {m : ℕ} (G : DAG m) {ι : Type*} (I : Finset ι) (N : ℝ)
    (S V : ι → Fin m → ℝ) (A : MonotoneActivation G ι)
    (lamMin lamMax Vmax β : Fin m → ℝ) (j : Fin m) (k : ℤ) : ℝ :=
  signedEvenAlg G I N S V A.toBimonotone lamMin lamMax Vmax β j k

/-- **Theorem B1 (`multiLevel_loo_risk_le`)**: Exact finite-sample distribution-free LOO risk
    control for `MultiLevel-DAG-MultiRisk` on ALL monotone parent-gated DAGs (Classes I-III)
    with repaired shift `δ_j = Vmax j / (n + 1)` (immediate specialization of Theorem D). -/
theorem multiLevel_loo_risk_le {m n : ℕ} (G : DAG m)
    {S V : Fin (n + 1) → Fin m → ℝ} (A : MonotoneActivation G (Fin (n + 1)))
    {lamMin lamMax Vmax β : Fin m → ℝ}
    (hdom : ∀ j, lamMin j ≤ lamMax j)
    (hSmax : ∀ i j, S i j ≤ lamMax j)
    (hV0 : ∀ i j, 0 ≤ V i j) (hVmax : ∀ i j, V i j ≤ Vmax j)
    (hβ : ∀ j, 0 ≤ β j) (j : Fin m) :
    (∑ i : Fin (n + 1),
      let lamHat := fun u =>
        multiLevelAlg G (Finset.univ.erase i) ((n : ℝ) + 1) S V A lamMin lamMax Vmax β u 1
      lossOf (A.act j i lamHat) (S i j) (lamHat j) (V i j)) / ((n : ℝ) + 1) ≤ β j :=
  signed_loo_risk_le G A.toBimonotone hdom hSmax hV0 hVmax hβ j

/-!
### Theorem B2: Repaired Fixed-Gap O(1/n) Tightness on Class II Recursive Monotone Reachability DAGs
-/

/-- Lift a Class II `RecMonotoneGate` `Φ` into a `MonotoneActivation`. -/
def RecMonotoneGate.toMonotoneActivation {m : ℕ} {G : DAG m} (Φ : RecMonotoneGate G)
    {ι : Type*} (S : ι → Fin m → ℝ) : MonotoneActivation G ι where
  actSet := fun j i => {lam | recReach G Φ S i lam j}
  local_anc := fun _ _ _ _ h => recReach_local_anc G Φ h
  mono := fun _ _ _ _ h => recReach_mono G Φ h

/-- **Lemma L4.4(1) (`backward_walk_false`)**: If `¬recReach G Φ S i lam j`, then some
    ancestor `u ∈ anc j` is reached (`recReach u`) and fails (`lam u < S i u`). -/
lemma backward_walk_false {m : ℕ} (G : DAG m) (Φ : RecMonotoneGate G) {ι : Type*}
    {S : ι → Fin m → ℝ} {i : ι} {lam : Fin m → ℝ} {j : Fin m}
    (hnot : ¬recReach G Φ S i lam j) :
    ∃ u ∈ G.anc j, recReach G Φ S i lam u ∧ lam u < S i u := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    unfold recReach at hnot
    rw [evalRecBool_eq] at hnot
    by_cases hemp : G.pa j = ∅
    · simp [hemp] at hnot
    · rw [ite_eq_right hemp] at hnot
      -- Since phi j (fun _ => true) = true, some parent v ∈ pa j has input bit false
      have hex : ∃ v ∈ G.pa j,
          ¬(recReach G Φ S i lam v ∧ S i v ≤ lam v) := by
        by_contra hall
        push Not at hall
        have htrue : Φ.phi j (fun u =>
            evalRecBool G Φ u (fun w => @decide (S i w ≤ lam w) (Classical.propDecidable _)) &&
            @decide (S i u ≤ lam u) (Classical.propDecidable _)) = true := by
          rw [← Φ.all_true j]
          refine Φ.local_pa j _ _ fun v hv => ?_
          have ⟨hr, hs⟩ := hall v hv
          unfold recReach at hr
          simp [hr, hs]
        exact hnot htrue
      obtain ⟨v, hv, hvfail⟩ := hex
      by_cases hRv : recReach G Φ S i lam v
      · have hgt : lam v < S i v := by
          by_contra hle; push Not at hle; exact hvfail ⟨hRv, hle⟩
        exact ⟨v, G.pa_subset_anc j hv, hRv, hgt⟩
      · obtain ⟨u, hu, hRu, hgt⟩ := ih v (G.topo j v hv) hRv
        exact ⟨u, G.anc_trans hu (G.pa_subset_anc j hv), hRu, hgt⟩

/-- **Lemma L4.4(2) (`backward_walk_diff`)**: For any `lam ≤ lam'`, if `recReach lam' j ∧
¬recReach lam j`,
    then some ancestor `u ∈ anc j` satisfies `recReach lam u ∧ lam u < S i u ≤ lam' u`
    (crucially, `recReach` holds at the LOWER vector `lam`!). -/
lemma backward_walk_diff {m : ℕ} (G : DAG m) (Φ : RecMonotoneGate G) {ι : Type*}
    {S : ι → Fin m → ℝ} {i : ι} {lam lam' : Fin m → ℝ} {j : Fin m}
    (hle : ∀ u ∈ G.anc j, lam u ≤ lam' u)
    (h1 : recReach G Φ S i lam' j) (h0 : ¬recReach G Φ S i lam j) :
    ∃ u ∈ G.anc j, recReach G Φ S i lam u ∧ lam u < S i u ∧ S i u ≤ lam' u := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    unfold recReach at h1 h0
    rw [evalRecBool_eq] at h1 h0
    by_cases hemp : G.pa j = ∅
    · simp [hemp] at h0
    · rw [ite_eq_right hemp] at h1 h0
      -- By monotonicity of phi j, some parent v ∈ pa j has bit true at lam' and false at lam
      have hex : ∃ v ∈ G.pa j,
          (recReach G Φ S i lam' v ∧ S i v ≤ lam' v) ∧
          ¬(recReach G Φ S i lam v ∧ S i v ≤ lam v) := by
        by_contra hall
        have htrue : Φ.phi j (fun u =>
            evalRecBool G Φ u (fun w => @decide (S i w ≤ lam w) (Classical.propDecidable _)) &&
            @decide (S i u ≤ lam u) (Classical.propDecidable _)) = true := by
          refine Φ.mono j _ _ (fun v hv hv' => ?_) h1
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hv' ⊢
          by_contra hnot
          exact hall ⟨v, hv, hv', hnot⟩
        exact h0 htrue
      obtain ⟨v, hv, ⟨hRv', hSv'⟩, hvfail⟩ := hex
      by_cases hRv : recReach G Φ S i lam v
      · have hgt : lam v < S i v := by
          by_contra hle'; push Not at hle'; exact hvfail ⟨hRv, hle'⟩
        exact ⟨v, G.pa_subset_anc j hv, hRv, hgt, hSv'⟩
      · have hle_v : ∀ w ∈ G.anc v, lam w ≤ lam' w :=
          fun w hw => hle w (G.anc_trans hw (G.pa_subset_anc j hv))
        obtain ⟨u, hu, hRu, hgt, hle'⟩ := ih v (G.topo j v hv) hle_v hRv' hRv
        exact ⟨u, G.anc_trans hu (G.pa_subset_anc j hv), hRu, hgt, hle'⟩

/-- Monotonicity of `symOddOracle` in `k : ℤ` (for all `j` and `k`, `Γ_j^{(2k-1)} ≤
Γ_j^{(2k+1)}`). -/
lemma symOddOracle_mono_step {m n : ℕ} (G : DAG m)
    (S V : Fin (n + 1) → Fin m → ℝ) (A : BimonotoneActivation G (Fin (n + 1)))
    (lamMin lamMax Vmax β : Fin m → ℝ)
    (hdom : ∀ j, lamMin j ≤ lamMax j)
    (hV0 : ∀ i j, 0 ≤ V i j) (hVmax : ∀ i j, V i j ≤ Vmax j) (j : Fin m) (k : ℤ) :
    symOddOracle G S V A lamMin lamMax Vmax β j k ≤
      symOddOracle G S V A lamMin lamMax Vmax β j (k + 1) :=
  le_trans (signed_sandwich G S V A lamMin lamMax Vmax β hdom hV0 hVmax ⟨0, Nat.succ_pos n⟩ j k).1
    (signed_sandwich G S V A lamMin lamMax Vmax β hdom hV0 hVmax ⟨0, Nat.succ_pos n⟩ j k).2

lemma symOddOracle_mono {m n : ℕ} (G : DAG m)
    (S V : Fin (n + 1) → Fin m → ℝ) (A : BimonotoneActivation G (Fin (n + 1)))
    (lamMin lamMax Vmax β : Fin m → ℝ)
    (hdom : ∀ j, lamMin j ≤ lamMax j)
    (hV0 : ∀ i j, 0 ≤ V i j) (hVmax : ∀ i j, V i j ≤ Vmax j)
    (j : Fin m) {k₁ k₂ : ℤ} (hk : k₁ ≤ k₂) :
    symOddOracle G S V A lamMin lamMax Vmax β j k₁ ≤
      symOddOracle G S V A lamMin lamMax Vmax β j k₂ := by
  obtain ⟨t, ht⟩ := Int.le.dest hk
  rw [← ht]
  clear ht hk k₂
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep :=
      symOddOracle_mono_step G S V A lamMin lamMax Vmax β hdom hV0 hVmax j (k₁ + (t : ℤ))
    have hEq : k₁ + ((t + 1 : ℕ) : ℤ) = k₁ + (t : ℤ) + 1 := by push_cast; ring
    rw [hEq]
    exact le_trans ih hstep


end SignedAndMultiLevelSection
end SolveAll.GraphStructuredMultipleRiskControl

end

end Papers.multirisk_dag
