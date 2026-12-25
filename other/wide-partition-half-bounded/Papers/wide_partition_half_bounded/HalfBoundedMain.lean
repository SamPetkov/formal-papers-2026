module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "A Purely Analytic All-q Resolution of the Wide Partition and Latin Tableau
Conjectures Under the Half-Bounded Aspect Condition lambda_1 <= 2 lambda_ell",
Hexagon 2612.01620v1 (2026), https://hexagonmath.org/2612.01620v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/wide-partition-all-q-half-bounded-lean/tree/c14a02711b030abaffffe286fa503c0ce4554f2d
-/

public import Papers.wide_partition_half_bounded.HalfBoundedMainHelpers

/-!
# All-q Half-Bounded Wide Partition, Latin Tableau, Sharpness, and Beyond-Vlach Witnesses

Main theorems (`half_bounded_isLatin`, `half_bounded_isWide`, `half_bounded_CDSColorable`,
`sharpness_factor_of_2`, `wideness_quadratic_closed_form_equiv`, and `q = 6, 7` witnesses).
-/

namespace Papers.wide_partition_half_bounded

@[expose] public section

open Finset BigOperators

namespace HalfBoundedWPC

/-- Case 0 (`ell ≤ k`, squarish subcase): two applications of Kőnig's Theorem. -/
private lemma half_bounded_isLatin_case0 (μ : YoungDiagram) (ell n k m : ℕ)
    (hell_eq : ell = μ.colLen 0) (hn_eq : n = μ.rowLen 0)
    (hk_eq : k = μ.rowLen (ell - 1)) (hm_eq : m = n - k)
    (hm_le_k : m ≤ k) (hcase0 : ell ≤ k) : IsLatin μ := by
  classical
  let R_edges : Finset (Fin ell × Fin m) :=
    Finset.univ.filter fun e => k + e.2.val < μ.rowLen e.1.val
  have hR_row : ∀ i : Fin ell, (R_edges.filter fun e => e.1 = i).card ≤ k := by
    intro i
    have hinj : Set.InjOn (Prod.snd : Fin ell × Fin m → Fin m)
        ↑(R_edges.filter fun e => e.1 = i) := by
      intro e₁ h1 e₂ h2 h2eq
      have h1' := (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2
      have h2' := (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2
      exact Prod.ext (h1'.trans h2'.symm) h2eq
    calc (R_edges.filter fun e => e.1 = i).card
        = ((R_edges.filter fun e => e.1 = i).image Prod.snd).card :=
            (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = m := by simp
      _ ≤ k := hm_le_k
  have hR_col : ∀ u : Fin m, (R_edges.filter fun e => e.2 = u).card ≤ k := by
    intro u
    have hinj : Set.InjOn (Prod.fst : Fin ell × Fin m → Fin ell)
        ↑(R_edges.filter fun e => e.2 = u) := by
      intro e₁ h1 e₂ h2 h1eq
      have h1' := (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2
      have h2' := (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2
      exact Prod.ext h1eq (h1'.trans h2'.symm)
    calc (R_edges.filter fun e => e.2 = u).card
        = ((R_edges.filter fun e => e.2 = u).image Prod.fst).card :=
            (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin ell)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = ell := by simp
      _ ≤ k := hcase0
  obtain ⟨cR, hcR_lt, hcR_row, hcR_col⟩ := konig_edge_coloring R_edges k hR_row hR_col
  apply left_block_completion μ ell n k m hell_eq hn_eq hk_eq hm_eq cR
  · intro e he
    exact lt_of_lt_of_le (hcR_lt e he) (hk_eq ▸ rowLen_le_of_le μ (by omega))
  · exact hcR_row
  · exact hcR_col
  · intro s
    have hcol_le : μ.colLen s.val ≤ ell := hell_eq ▸ colLen_le_of_le μ (Nat.zero_le _)
    omega

/-- **Theorem A1 (Main Unconditional All-$q$ Half-Bounded Wide Partition & Latin Tableau Theorem):**
For EVERY Young diagram `μ` (arbitrary number `q ≥ 1` of distinct part sizes) satisfying
`μ ▷eq μ'` and `μ₁ ≤ 2 * μ_ℓ`, `μ` is **Latin** (`IsLatin μ`). -/
theorem half_bounded_isLatin (μ : YoungDiagram)
    (hdom : Dominates μ μ.transpose) (hhalf : IsHalfBounded μ) :
    IsLatin μ := by
  classical
  set ell := μ.colLen 0 with hell_eq
  set n := μ.rowLen 0 with hn_eq
  by_cases hell0 : ell = 0
  · refine ⟨fun _ => 0, fun c => absurd (cell_fst_lt_colLen μ c) (by omega),
      fun c => absurd (cell_fst_lt_colLen μ c) (by omega),
      fun c => absurd (cell_fst_lt_colLen μ c) (by omega)⟩
  have hell_pos : 0 < ell := Nat.pos_of_ne_zero hell0
  set k := μ.rowLen (ell - 1) with hk_eq
  have hk_pos : 0 < k := by
    have hmem : (ell - 1, 0) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
    exact YoungDiagram.mem_iff_lt_rowLen.mp hmem
  have hhalf_k : n ≤ 2 * k := (isHalfBounded_iff_last μ hell_pos).mp hhalf
  set m := n - k with hm_eq
  have hm_le_k : m ≤ k := by omega
  let R_edges : Finset (Fin ell × Fin m) :=
    Finset.univ.filter fun e => k + e.2.val < μ.rowLen e.1.val
  by_cases hcase0 : ell ≤ k
  · exact half_bounded_isLatin_case0 μ ell n k m hell_eq hn_eq hk_eq hm_eq hm_le_k hcase0
  · -- **Main Case (`k < ell ≤ n ≤ 2k`):** Steps 1–6!
    have hk_lt_ell : k < ell := Nat.lt_of_not_ge hcase0
    set p := μ.rowLen k - k with hp_eq
    have hh_short : ∀ u : ℕ, p ≤ u → μ.colLen (k + u) ≤ k := by
      intro u hu
      by_contra hgt
      have hlt : k < μ.colLen (k + u) := Nat.lt_of_not_ge hgt
      have hlt_r : k + u < μ.rowLen k := by
        rw [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen]; exact hlt
      omega
    have hh_tall : ∀ t : Fin p, k < μ.colLen (k + t.val) := by
      intro t
      rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen]; omega
    -- Steps 1–4: Red set `Z_edges` + `redSym`
    obtain ⟨Z_edges, redSym, hZ_sub_R, hbudget, hred_bounds, hred_row_inj, hred_col_inj,
      hred_col_cnt, hred_sym_cnt⟩ :=
      assemble_red_set μ ell n k m p hell_eq hn_eq hk_eq hm_eq hp_eq hdom hk_lt_ell hhalf_k
    -- Step 5: Blue equitable `k`-edge-coloring via de Werra's Theorem
    let G_blue : Finset (Fin ell × Fin m) := R_edges \ Z_edges
    have hblue_card : k * (ell - k) ≤ G_blue.card := by
      rw [Finset.card_sdiff_of_subset hZ_sub_R]; omega
    have hblue_row : ∀ i : Fin ell, (G_blue.filter fun e => e.1 = i).card ≤ k := by
      intro i
      have hinj : Set.InjOn (Prod.snd : Fin ell × Fin m → Fin m) ↑(G_blue.filter fun e => e.1 =
          i) := by
        intro e₁ h1 e₂ h2 h2eq
        have h1' := (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2
        have h2' := (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2
        exact Prod.ext (h1'.trans h2'.symm) h2eq
      calc (G_blue.filter fun e => e.1 = i).card
          = ((G_blue.filter fun e => e.1 = i).image Prod.snd).card :=
              (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = m := by simp
        _ ≤ k := hm_le_k
    have hblue_col : ∀ u : Fin m, (G_blue.filter fun e => e.2 = u).card ≤ k := by
      intro u
      have hRu_card : (R_edges.filter fun e => e.2 = u).card = μ.colLen (k + u.val) := by
        have hcol_le : μ.colLen (k + u.val) ≤ ell := hell_eq ▸ colLen_le_of_le μ (Nat.zero_le _)
        have hbij : (R_edges.filter fun e => e.2 = u).card =
            (Finset.range (μ.colLen (k + u.val))).card := by
          refine Finset.card_bij (fun e _ => e.1.val) ?_ ?_ ?_
          · intro e he
            rcases Finset.mem_filter.mp he with ⟨heR, heu⟩
            have hlt : k + e.2.val < μ.rowLen e.1.val := (Finset.mem_filter.mp heR).2
            rw [heu] at hlt
            rw [Finset.mem_range, ← YoungDiagram.mem_iff_lt_colLen,
                YoungDiagram.mem_iff_lt_rowLen]; exact hlt
          · intro e₁ h1 e₂ h2 h1eq
            exact Prod.ext (Fin.ext h1eq) ((Finset.mem_filter.mp h1).2.trans
                (Finset.mem_filter.mp h2).2.symm)
          · intro r' hr'
            rw [Finset.mem_range] at hr'
            have hlt_r : k + u.val < μ.rowLen r' := by
              rw [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen]; exact hr'
            exact ⟨(⟨r', lt_of_lt_of_le hr' hcol_le⟩, u),
              Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_r⟩, rfl⟩, rfl⟩
        rw [hbij, Finset.card_range]
      have hsplit : (G_blue.filter fun e => e.2 = u).card + (Z_edges.filter fun e => e.2 = u).card =
          (R_edges.filter fun e => e.2 = u).card := by
        have hdisj : Disjoint (G_blue.filter fun e => e.2 = u) (Z_edges.filter fun e => e.2 =
            u) := by
          rw [Finset.disjoint_left]
          intro e he1 he2
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp he1).1).2 (Finset.mem_filter.mp he2).1
        have hunion : (G_blue.filter fun e => e.2 = u) ∪ (Z_edges.filter fun e => e.2 = u) =
            (R_edges.filter fun e => e.2 = u) := by
          ext e
          simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨hG, hu⟩ | ⟨hZ, hu⟩)
            · exact ⟨(Finset.mem_sdiff.mp hG).1, hu⟩
            · exact ⟨hZ_sub_R hZ, hu⟩
          · rintro ⟨hR, hu⟩
            by_cases hZ : e ∈ Z_edges
            · exact Or.inr ⟨hZ, hu⟩
            · exact Or.inl ⟨Finset.mem_sdiff.mpr ⟨hR, hZ⟩, hu⟩
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      by_cases hup : u.val < p
      · have hZu : μ.colLen (k + u.val) - k ≤ (Z_edges.filter fun e => e.2 = u).card := by
          have heq : (Z_edges.filter fun e => e.2 = u) = Z_edges.filter fun z => z.2.val =
              u.val := by
            ext z; simp [Fin.ext_iff]
          rw [heq]; exact hred_col_cnt ⟨u.val, hup⟩
        have hku := hh_tall ⟨u.val, hup⟩
        omega
      · have hshort := hh_short u.val (Nat.le_of_not_lt hup)
        omega
    obtain ⟨cB, hcB_prop, _, hcB_ge⟩ :=
        de_werra_equitable_edge_coloring G_blue k hblue_row hblue_col
    -- Step 6: Combine Red + Blue and complete the Left Block!
    let fR : Fin ell × Fin m → ℕ := fun z => if z ∈ Z_edges then redSym z else cB z
    apply left_block_completion μ ell n k m hell_eq hn_eq hk_eq hm_eq fR
    · intro z hz
      dsimp only [fR]; split_ifs with hZ
      · exact (hred_bounds z hZ).2
      · exact lt_of_lt_of_le (hcB_prop.1 z (Finset.mem_sdiff.mpr ⟨hz,
            hZ⟩)) (hk_eq ▸ rowLen_le_of_le μ (by omega))
    · intro z₁ h1 z₂ h2 hr hfeq
      dsimp only [fR] at hfeq
      by_cases hZ1 : z₁ ∈ Z_edges <;> by_cases hZ2 : z₂ ∈ Z_edges <;> simp only [hZ1, hZ2,
          ↓reduceIte] at hfeq
      · exact hred_row_inj z₁ hZ1 z₂ hZ2 hr hfeq
      · have := (hred_bounds z₁ hZ1).1; have := hcB_prop.1 z₂ (Finset.mem_sdiff.mpr ⟨h2, hZ2⟩)
        omega
      · have := (hred_bounds z₂ hZ2).1; have := hcB_prop.1 z₁ (Finset.mem_sdiff.mpr ⟨h1, hZ1⟩)
        omega
      · exact hcB_prop.2.1 z₁ (Finset.mem_sdiff.mpr ⟨h1, hZ1⟩) z₂ (Finset.mem_sdiff.mpr ⟨h2,
            hZ2⟩) hr hfeq
    · intro z₁ h1 z₂ h2 hc hfeq
      dsimp only [fR] at hfeq
      by_cases hZ1 : z₁ ∈ Z_edges <;> by_cases hZ2 : z₂ ∈ Z_edges <;> simp only [hZ1, hZ2,
          ↓reduceIte] at hfeq
      · exact hred_col_inj z₁ hZ1 z₂ hZ2 hc hfeq
      · have := (hred_bounds z₁ hZ1).1; have := hcB_prop.1 z₂ (Finset.mem_sdiff.mpr ⟨h2, hZ2⟩)
        omega
      · have := (hred_bounds z₂ hZ2).1; have := hcB_prop.1 z₁ (Finset.mem_sdiff.mpr ⟨h1, hZ1⟩)
        omega
      · exact hcB_prop.2.2 z₁ (Finset.mem_sdiff.mpr ⟨h1, hZ1⟩) z₂ (Finset.mem_sdiff.mpr ⟨h2,
            hZ2⟩) hc hfeq
    · intro s
      by_cases hsk : s.val < k
      · have hsub : G_blue.filter (fun z => cB z = s.val) ⊆ R_edges.filter (fun z => fR z =
            s.val) := by
          intro z hz
          rcases Finset.mem_filter.mp hz with ⟨hzB, hcz⟩
          rcases Finset.mem_sdiff.mp hzB with ⟨hzR, hzNotZ⟩
          exact Finset.mem_filter.mpr ⟨hzR, by simp [fR, hzNotZ, hcz]⟩
        have hge1 : ell - k ≤ (G_blue.filter fun z => cB z = s.val).card := by
          have hdiv : ell - k ≤ G_blue.card / k := by
            rw [Nat.le_div_iff_mul_le hk_pos, Nat.mul_comm]; exact hblue_card
          exact le_trans hdiv (hcB_ge s.val hsk)
        have hge2 := le_trans hge1 (Finset.card_le_card hsub)
        dsimp only [R_edges] at hge2
        have hcol_le : μ.colLen s.val ≤ ell := hell_eq ▸ colLen_le_of_le μ (Nat.zero_le _)
        omega
      · have hks : k ≤ s.val := Nat.le_of_not_lt hsk
        by_cases htp : s.val - k < p
        · let t : Fin p := ⟨s.val - k, htp⟩
          have hsub : Z_edges.filter (fun z => redSym z =
              k + t.val) ⊆ R_edges.filter (fun z => fR z = s.val) := by
            intro z hz
            rcases Finset.mem_filter.mp hz with ⟨hzZ, hrs⟩
            refine Finset.mem_filter.mpr ⟨hZ_sub_R hzZ, ?_⟩
            simp only [fR, ite_eq_left hzZ, hrs]; dsimp [t]; omega
          have hge := le_trans (hred_sym_cnt t) (Finset.card_le_card hsub)
          dsimp only [R_edges] at hge
          have hkt : k + t.val = s.val := by dsimp [t]; omega
          have htall := hh_tall t
          rw [hkt] at htall hge
          omega
        · have hcol_le : μ.colLen s.val ≤ k := by
            have := hh_short (s.val - k) (Nat.le_of_not_lt htp)
            rwa [Nat.add_sub_of_le hks] at this
          omega

/-- Corollary: Every half-bounded dominant partition is wide (`IsWide μ`). -/
theorem half_bounded_isWide (μ : YoungDiagram)
    (hdom : Dominates μ μ.transpose) (hhalf : IsHalfBounded μ) :
    IsWide μ :=
  (half_bounded_isLatin μ hdom hhalf).isWide

/-- **Theorem A2 (Part 1 — Single-Dominance Equivalence):**
For every half-bounded Young diagram `μ` (`λ₁ ≤ 2 λ_ℓ`),
`Dominates μ μ.transpose ↔ IsWide μ ↔ IsLatin μ`. -/
theorem half_bounded_equiv (μ : YoungDiagram) (hhalf : IsHalfBounded μ) :
    (Dominates μ μ.transpose ↔ IsWide μ) ∧ (IsWide μ ↔ IsLatin μ) := by
  refine ⟨⟨fun hd => half_bounded_isWide μ hd hhalf, fun hw => hw.isSuffixWide.dominates_transpose⟩,
    ⟨fun hw => half_bounded_isLatin μ hw.isSuffixWide.dominates_transpose hhalf,
        fun hL => hL.isWide⟩⟩

/-- **Theorem A1 (`CDSColorable` — Row Form):** Every half-bounded dominant Young diagram has
a CDS-colorable rook graph (`SimpleGraph.CDSColorable (YoungDiagram.toSimpleGraph μ)`). -/
theorem half_bounded_CDSColorable (μ : YoungDiagram)
    (hdom : Dominates μ μ.transpose) (hhalf : IsHalfBounded μ) :
    SimpleGraph.CDSColorable (YoungDiagram.toSimpleGraph μ) :=
  (half_bounded_isLatin μ hdom hhalf).to_CDSColorable

/-- **Theorem A1 (`CDSColorable` — Transpose / Column Form):** If `μ.transpose` is dominant and
half-bounded, then `μ.toSimpleGraph` is also CDS-colorable. -/
theorem half_bounded_transpose_CDSColorable (μ : YoungDiagram)
    (hdom : Dominates μ.transpose μ) (hhalf : IsHalfBounded μ.transpose) :
    SimpleGraph.CDSColorable (YoungDiagram.toSimpleGraph μ) :=
  IsLatin.transpose_to_CDSColorable (half_bounded_isLatin μ.transpose
    (by simpa [YoungDiagram.transpose_transpose] using hdom) hhalf)

-- ============================================================================
-- SECTION 5: THEOREM A2 — EXACT SHARPNESS AT λ₁ = 2 λ_ℓ + 1
-- ============================================================================

lemma sharpnessDiagram_rowLen (k i : ℕ) :
    (sharpnessDiagram k).rowLen i =
        if i < k then 2 * k + 1 else if i < 2 * k + 1 then k else 0 := by
  rw [sharpnessDiagram, rowLen_ofRowLens_eq_getD]
  unfold sharpnessRowLens
  by_cases h1 : i < k
  · have hlen : i < (List.replicate k (2 * k + 1) ++ List.replicate (k + 1) k).length := by
      simp; omega
    have hl : i < (List.replicate k (2 * k + 1)).length := by simp [h1]
    rw [ite_eq_left h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some,
      List.getElem_append_left hl, List.getElem_replicate]
  · rw [ite_eq_right h1]
    by_cases h2 : i < 2 * k + 1
    · have hlen : i < (List.replicate k (2 * k + 1) ++ List.replicate (k + 1) k).length := by
        simp; omega
      have hr : (List.replicate k (2 * k + 1)).length ≤ i := by simp; omega
      rw [ite_eq_left h2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen,
          Option.getD_some,
        List.getElem_append_right hr, List.getElem_replicate]
    · have hge : (List.replicate k (2 * k + 1) ++ List.replicate (k + 1) k).length ≤ i := by
        simp; omega
      rw [ite_eq_right h2, List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none]

/-- `sharpnessDiagram k` is exact self-conjugate (`λ^(k) = (λ^(k))'`). -/
theorem sharpnessDiagram_self_conjugate (k : ℕ) :
    (sharpnessDiagram k).transpose = sharpnessDiagram k := by
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells,
    YoungDiagram.mem_transpose, Prod.swap_prod_mk,
    YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen,
    sharpnessDiagram_rowLen, sharpnessDiagram_rowLen]
  split_ifs <;> omega

theorem sharpnessDiagram_dominates (k : ℕ) :
    Dominates (sharpnessDiagram k) (sharpnessDiagram k).transpose := by
  rw [sharpnessDiagram_self_conjugate]
  intro a; exact le_rfl

/-- **Theorem A2 (Exact Sharpness at `λ₁ = 2 λ_ℓ + 1`):**
For every `k ≥ 1`, `λ^(k) = ((2k+1)^k, k^{k+1})` is self-conjugate (hence `λ^(k) ▷eq (λ^(k))'`)
with `λ₁ = 2k + 1 = 2 * λ_ℓ + 1`, yet its suffix `(k^{k+1})` fails dominance at index `k`, so
`λ^(k)` is neither suffix-wide, nor wide, nor Latin.
(This shows sharpness of the half-bounded sufficient condition `λ₁ ≤ 2 λ_ℓ` for wideness, NOT
a counterexample to the Wide Partition Conjecture.) -/
theorem sharpness_factor_of_2 (k : ℕ) (hk : 1 ≤ k) :
    (sharpnessDiagram k).rowLen 0 = 2 * k + 1 ∧
    (sharpnessDiagram k).colLen 0 = 2 * k + 1 ∧
    (sharpnessDiagram k).rowLen ((sharpnessDiagram k).colLen 0 - 1) = k ∧
    (sharpnessDiagram k).transpose = sharpnessDiagram k ∧
    Dominates (sharpnessDiagram k) (sharpnessDiagram k).transpose ∧
    ¬ IsSuffixWide (sharpnessDiagram k) ∧
    ¬ IsWide (sharpnessDiagram k) ∧
    ¬ IsLatin (sharpnessDiagram k) := by
  have h0k : 0 < k := by omega
  have hrow0 : (sharpnessDiagram k).rowLen 0 = 2 * k + 1 := by
    rw [sharpnessDiagram_rowLen, ite_eq_left h0k]
  have hcol0 : (sharpnessDiagram k).colLen 0 = 2 * k + 1 := by
    rw [← YoungDiagram.rowLen_transpose, sharpnessDiagram_self_conjugate]; exact hrow0
  have hlast : (sharpnessDiagram k).rowLen ((sharpnessDiagram k).colLen 0 - 1) = k := by
    rw [hcol0, sharpnessDiagram_rowLen, ite_eq_right (by omega), ite_eq_left (by omega)]
  have hnotSW : ¬ IsSuffixWide (sharpnessDiagram k) := by
    intro hSW
    have hdom_k := hSW k k
    have hrl : (sharpnessDiagram k).rowLens = sharpnessRowLens k :=
      YoungDiagram.rowLens_ofRowLens_eq_self (by
        intro x hx
        unfold sharpnessRowLens at hx
        rw [List.mem_append, List.mem_replicate, List.mem_replicate] at hx
        omega)
    have hfilt : (sharpnessDiagram k).rowLens.filter (· ≤ k) = List.replicate (k + 1) k := by
      rw [hrl, sharpnessRowLens, List.filter_append]
      have h1 : (List.replicate k (2 * k + 1)).filter (· ≤ k) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx; rw [List.mem_replicate] at hx; simp; omega
      have h2 : (List.replicate (k + 1) k).filter (· ≤ k) = List.replicate (k + 1) k := by
        rw [List.filter_eq_self]
        intro x hx; rw [List.mem_replicate] at hx; simp [hx.2]
      rw [h1, h2, List.nil_append]
    let μ_suf := YoungDiagram.ofRowLens ((sharpnessDiagram k).rowLens.filter (· ≤ k))
      (List.sortedGE_iff_pairwise.mpr
        ((List.sortedGE_iff_pairwise.mp (sharpnessDiagram k).rowLens_sorted).sublist
            List.filter_sublist))
    have hrow_s : ∀ i, μ_suf.rowLen i = if i < k + 1 then k else 0 := by
      intro i
      dsimp only [μ_suf]
      rw [rowLen_ofRowLens_eq_getD, hfilt]
      by_cases hi : i < k + 1
      · have hlen : i < (List.replicate (k + 1) k).length := by simp [hi]
        rw [ite_eq_left hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen,
          Option.getD_some, List.getElem_replicate]
      · have hge : (List.replicate (k + 1) k).length ≤ i := by simp; omega
        rw [ite_eq_right hi, List.getD_eq_getElem?_getD, List.getElem?_eq_none hge,
            Option.getD_none]
    have hcol_s : ∀ j, j < k → μ_suf.colLen j = k + 1 := by
      intro j hj
      apply le_antisymm
      · by_contra hgt
        have hlt : k + 1 < μ_suf.colLen j := Nat.lt_of_not_ge hgt
        have hmem : (k + 1, j) ∈ μ_suf := YoungDiagram.mem_iff_lt_colLen.mpr hlt
        have hlt_r : j < μ_suf.rowLen (k + 1) := YoungDiagram.mem_iff_lt_rowLen.mp hmem
        rw [hrow_s] at hlt_r; simp at hlt_r
      · have hmem : (k, j) ∈ μ_suf := by
          rw [YoungDiagram.mem_iff_lt_rowLen, hrow_s]; simp [hj]
        have hlt : k < μ_suf.colLen j := YoungDiagram.mem_iff_lt_colLen.mp hmem
        omega
    have hlhs : ∑ j ∈ Finset.range k, μ_suf.transpose.rowLen j = k * (k + 1) := by
      have heq : ∀ j ∈ Finset.range k, μ_suf.transpose.rowLen j = k + 1 := fun j hj => by
        rw [YoungDiagram.rowLen_transpose]; exact hcol_s j (Finset.mem_range.mp hj)
      rw [Finset.sum_congr rfl heq, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hrhs : ∑ i ∈ Finset.range k, μ_suf.rowLen i = k * k := by
      have heq : ∀ i ∈ Finset.range k, μ_suf.rowLen i = k := fun i hi => by
        rw [hrow_s, ite_eq_left (by rw [Finset.mem_range] at hi; omega)]
      rw [Finset.sum_congr rfl heq, Finset.sum_const, Finset.card_range, smul_eq_mul]
    change ∑ j ∈ Finset.range k, μ_suf.transpose.rowLen j ≤
        ∑ i ∈ Finset.range k, μ_suf.rowLen i at hdom_k
    rw [hlhs, hrhs] at hdom_k
    nlinarith
  refine ⟨hrow0, hcol0, hlast, sharpnessDiagram_self_conjugate k, sharpnessDiagram_dominates k,
    hnotSW, fun hw => hnotSW hw.isSuffixWide, fun hL => hnotSW hL.isWide.isSuffixWide⟩

-- ============================================================================
-- SECTION 6: PROPOSITION A3 — CLOSED-FORM C(q+1, 2) WIDENESS EQUIVALENCE
-- ============================================================================

private lemma gPlus_symm (s a b : ℝ) : gPlus s a b = gPlus s b a := by
  unfold gPlus; ring_nf

private lemma rectWidePhi_symm (μ : YoungDiagram) (a b : ℝ) :
    rectWidePhi μ a b = rectWidePhi μ b a := by
  unfold rectWidePhi
  simp_rw [gPlus_symm]
  ring

private lemma rectWidePhi_zero_left (μ : YoungDiagram) (b : ℝ) :
    rectWidePhi μ 0 b = 0 := by
  unfold rectWidePhi
  have hzero : ∀ i ∈ Finset.range (μ.colLen 0), gPlus (μ.rowLen i : ℝ) 0 b = 0 := by
    intro i _
    unfold gPlus
    have h0 : (0 : ℝ) ≤ (μ.rowLen i : ℝ) := Nat.cast_nonneg _
    rw [min_eq_right h0]
    have hle : min (μ.rowLen i : ℝ) b ≤ (μ.rowLen i : ℝ) := min_le_left _ _
    exact max_eq_left (by linarith)
  rw [Finset.sum_eq_zero hzero]; ring

private lemma gPlus_convex_interval (s x y a b : ℝ) (hxy : x < y)
    (hxa : x ≤ a) (hay : a ≤ y) (hno : s ≤ x ∨ y ≤ s) :
    let t := (a - x) / (y - x)
    gPlus s a b ≤ (1 - t) * gPlus s x b + t * gPlus s y b := by
  intro t
  have hden : 0 < y - x := sub_pos.mpr hxy
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxa) (le_of_lt hden)
  have ht1 : 0 ≤ 1 - t := by
    have : t ≤ 1 := (div_le_one hden).mpr (by linarith)
    linarith
  have ha_eq : a = (1 - t) * x + t * y := by
    have hdiv : t * (y - x) = a - x := div_mul_cancel₀ (a - x) (ne_of_gt hden)
    linarith
  rcases hno with hsx | hys
  · have h1 : min s a = s := min_eq_left (by linarith)
    have h2 : min s x = s := min_eq_left hsx
    have h3 : min s y = s := min_eq_left (by linarith)
    unfold gPlus
    rw [h1, h2, h3]
    nlinarith
  · have h1 : min s a = a := min_eq_right (by linarith)
    have h2 : min s x = x := min_eq_right (by linarith)
    have h3 : min s y = y := min_eq_right hys
    unfold gPlus
    rw [h1, h2, h3]
    have hgx0 : 0 ≤ max 0 (x + min s b - s) := le_max_left _ _
    have hgy0 : 0 ≤ max 0 (y + min s b - s) := le_max_left _ _
    have hgx1 : x + min s b - s ≤ max 0 (x + min s b - s) := le_max_right _ _
    have hgy1 : y + min s b - s ≤ max 0 (y + min s b - s) := le_max_right _ _
    apply max_le
    · nlinarith
    · rw [ha_eq]
      have hid : ((1 - t) * x + t * y) + min s b - s =
          (1 - t) * (x + min s b - s) + t * (y + min s b - s) := by ring
      rw [hid]
      nlinarith

private lemma rectWidePhi_le_zero_of_nodes (μ : YoungDiagram) (b : ℝ) (hb : 0 ≤ b)
    (hnodes : ∀ s ∈ μ.rowLens, rectWidePhi μ (s : ℝ) b ≤ 0) :
    ∀ a : ℝ, 0 ≤ a → rectWidePhi μ a b ≤ 0 := by
  classical
  intro a ha
  by_cases hell0 : μ.colLen 0 = 0
  · unfold rectWidePhi; rw [hell0]; simp; nlinarith
  have hell_pos : 0 < μ.colLen 0 := Nat.pos_of_ne_zero hell0
  have hrow0_mem : μ.rowLen 0 ∈ μ.rowLens := by
    have hlen : 0 < μ.rowLens.length := by rw [μ.length_rowLens]; exact hell_pos
    have hget : μ.rowLens[0] = μ.rowLen 0 := μ.get_rowLens (h := hlen)
    rw [← hget]; exact List.getElem_mem hlen
  by_cases ha_big : (μ.rowLen 0 : ℝ) ≤ a
  · have hsum_eq : ∑ i ∈ Finset.range (μ.colLen 0), gPlus (μ.rowLen i : ℝ) a b =
        ∑ i ∈ Finset.range (μ.colLen 0), gPlus (μ.rowLen i : ℝ) (μ.rowLen 0 : ℝ) b := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi_le : (μ.rowLen i : ℝ) ≤ (μ.rowLen 0 : ℝ) := by
        exact_mod_cast rowLen_le_of_le μ (Nat.zero_le i)
      unfold gPlus
      rw [min_eq_left (le_trans hi_le ha_big), min_eq_left hi_le]
    have h0 := hnodes (μ.rowLen 0) hrow0_mem
    unfold rectWidePhi at h0 ⊢
    rw [hsum_eq]
    nlinarith
  · push Not at ha_big
    let S : Finset ℝ := insert 0 (μ.rowLens.map (fun s : ℕ => (s : ℝ))).toFinset
    have hS_le : ∀ x ∈ S, rectWidePhi μ x b ≤ 0 := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · rw [rectWidePhi_zero_left]
      · rw [List.mem_toFinset, List.mem_map] at hx'
        rcases hx' with ⟨s, hs, rfl⟩
        exact hnodes s hs
    have h0S : (0 : ℝ) ∈ S := Finset.mem_insert_self _ _
    have htopS : (μ.rowLen 0 : ℝ) ∈ S :=
      Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr ⟨μ.rowLen 0, hrow0_mem,
          rfl⟩))
    let S_le := S.filter fun x => x ≤ a
    let S_ge := S.filter fun y => a ≤ y
    have hSle_ne : S_le.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨h0S, ha⟩⟩
    have hSge_ne : S_ge.Nonempty :=
        ⟨(μ.rowLen 0 : ℝ), Finset.mem_filter.mpr ⟨htopS, le_of_lt ha_big⟩⟩
    let x := S_le.max' hSle_ne
    let y := S_ge.min' hSge_ne
    have hx_mem : x ∈ S_le := Finset.max'_mem S_le hSle_ne
    have hy_mem : y ∈ S_ge := Finset.min'_mem S_ge hSge_ne
    have hxS : x ∈ S := (Finset.mem_filter.mp hx_mem).1
    have hyS : y ∈ S := (Finset.mem_filter.mp hy_mem).1
    have hxa : x ≤ a := (Finset.mem_filter.mp hx_mem).2
    have hay : a ≤ y := (Finset.mem_filter.mp hy_mem).2
    by_cases hxy : x = y
    · have hax : a = x := le_antisymm (hxy ▸ hay) hxa
      rw [hax]; exact hS_le x hxS
    · have hxy_lt : x < y := lt_of_le_of_ne (le_trans hxa hay) hxy
      let t := (a - x) / (y - x)
      have hden : 0 < y - x := sub_pos.mpr hxy_lt
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxa) (le_of_lt hden)
      have ht1 : 0 ≤ 1 - t := by
        have : t ≤ 1 := (div_le_one hden).mpr (by linarith)
        linarith
      have hconv_sum : ∑ i ∈ Finset.range (μ.colLen 0), gPlus (μ.rowLen i : ℝ) a b ≤
          (1 - t) * (∑ i ∈ Finset.range (μ.colLen 0), gPlus (μ.rowLen i : ℝ) x b) +
          t * (∑ i ∈ Finset.range (μ.colLen 0), gPlus (μ.rowLen i : ℝ) y b) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i hi => ?_
        have hi_mem : (μ.rowLen i : ℝ) ∈ S := by
          have hlen : i < μ.rowLens.length := by rw [μ.length_rowLens]; exact Finset.mem_range.mp hi
          have hget : μ.rowLens[i] = μ.rowLen i := μ.get_rowLens (h := hlen)
          exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr
            (List.mem_map.mpr ⟨μ.rowLen i, hget ▸ List.getElem_mem hlen, rfl⟩))
        have hno : (μ.rowLen i : ℝ) ≤ x ∨ y ≤ (μ.rowLen i : ℝ) := by
          by_cases hle : (μ.rowLen i : ℝ) ≤ a
          · exact Or.inl (Finset.le_max' S_le _ (Finset.mem_filter.mpr ⟨hi_mem, hle⟩))
          · exact Or.inr (Finset.min'_le S_ge _ (Finset.mem_filter.mpr ⟨hi_mem,
                le_of_lt (lt_of_not_ge hle)⟩))
        exact gPlus_convex_interval (μ.rowLen i : ℝ) x y a b hxy_lt hxa hay hno
      have ha_eq : a = (1 - t) * x + t * y := by
        have hdiv : t * (y - x) = a - x := div_mul_cancel₀ (a - x) (ne_of_gt hden)
        linarith
      have hΦx : rectWidePhi μ x b ≤ 0 := hS_le x hxS
      have hΦy : rectWidePhi μ y b ≤ 0 := hS_le y hyS
      unfold rectWidePhi at hΦx hΦy ⊢
      have hab_eq : a * b = (1 - t) * (x * b) + t * (y * b) := by rw [ha_eq]; ring
      rw [hab_eq]
      nlinarith

private lemma suffix_dom_to_rectWidePhi_le (μ ν : YoungDiagram) (s₁ s₂ M ell_ν : ℕ)
    (hM : M = s₁ + s₂ - 1) (hs1_pos : 0 < s₁) (hs2_pos : 0 < s₂)
    (hrl_ν : ν.rowLens = μ.rowLens.filter (· ≤ M)) (hell_ν : ell_ν = ν.colLen 0)
    (hdom_ν : Dominates ν ν.transpose) :
    rectWidePhi μ (s₁ : ℝ) (s₂ : ℝ) ≤ 0 := by
  have hdom_s1 : (∑ i : Fin ell_ν, min (ν.rowLen i.val) s₁) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin ell_ν => i.val < s₁), ν.rowLen i.val := by
    have hd := hdom_ν s₁
    have hlhs : ∑ j ∈ Finset.range s₁, ν.transpose.rowLen j =
        ∑ i : Fin ell_ν, min (ν.rowLen i.val) s₁ := by
      simp_rw [YoungDiagram.rowLen_transpose]
      rw [sum_colLen_eq_sum_min_rowLen, ← hell_ν, ← Fin.sum_univ_eq_sum_range]
    have hrhs : ∑ i ∈ Finset.range s₁, ν.rowLen i =
        ∑ i ∈ Finset.univ.filter (fun i : Fin ell_ν => i.val < s₁), ν.rowLen i.val := by
      have hsub : ∑ i ∈ Finset.range s₁, ν.rowLen i =
          ∑ i ∈ Finset.range (min ell_ν s₁), ν.rowLen i := by
        by_cases hle : s₁ ≤ ell_ν
        · rw [min_eq_right hle]
        · rw [min_eq_left (Nat.le_of_not_le hle)]
          symm
          refine Finset.sum_subset (Finset.range_mono (Nat.le_of_not_le hle)) fun i _ hi => ?_
          rw [Finset.mem_range] at hi
          exact rowLen_eq_zero_of_ge_colLen ν (by omega)
      rw [hsub]
      refine Finset.sum_bij (fun i hi => ⟨i,
          lt_of_lt_of_le (Finset.mem_range.mp hi) (min_le_left _ _)⟩) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            lt_of_lt_of_le (Finset.mem_range.mp hi) (min_le_right _ _)⟩
      · intro i₁ _ i₂ _ heq; exact congrArg Fin.val heq
      · intro i hi
        exact ⟨i.val, Finset.mem_range.mpr (lt_min i.isLt (Finset.mem_filter.mp hi).2), Fin.ext rfl⟩
    rw [hlhs, hrhs] at hd; exact hd
  have htwo := dominance_two_prefix_bound (fun i : Fin ell_ν => ν.rowLen i.val) s₁ s₂ hdom_s1
  have hsum_list : ∑ i ∈ Finset.range (μ.colLen 0), gPlus (μ.rowLen i : ℝ) (s₁ : ℝ) (s₂ : ℝ) =
      (μ.rowLens.map fun r : ℕ => gPlus (r : ℝ) (s₁ : ℝ) (s₂ : ℝ)).sum := by
    rw [← μ.length_rowLens, ← Fin.sum_univ_eq_sum_range, ← List.sum_ofFn]
    refine congrArg List.sum (List.ext_getElem (by simp) fun i h1 h2 => ?_)
    simp only [List.getElem_ofFn, List.getElem_map]
    rw [μ.get_rowLens (h := by simpa using h2)]
  have hfilt_sum : (μ.rowLens.map fun r : ℕ => gPlus (r : ℝ) (s₁ : ℝ) (s₂ : ℝ)).sum =
      ((μ.rowLens.filter (· ≤ M)).map fun r : ℕ => gPlus (r : ℝ) (s₁ : ℝ) (s₂ : ℝ)).sum := by
    have hgen : ∀ L : List ℕ,
        (L.map fun r : ℕ => gPlus (r : ℝ) (s₁ : ℝ) (s₂ : ℝ)).sum =
        ((L.filter (· ≤ M)).map fun r : ℕ => gPlus (r : ℝ) (s₁ : ℝ) (s₂ : ℝ)).sum := by
      intro L
      induction L with
      | nil => simp
      | cons r rest ih =>
        by_cases hr : r ≤ M
        · simp [hr, ih]
        · have hg0 : gPlus (r : ℝ) (s₁ : ℝ) (s₂ : ℝ) = 0 := by
            unfold gPlus
            have h1 : min (r : ℝ) (s₁ : ℝ) = (s₁ : ℝ) :=
                min_eq_right (by exact_mod_cast (show s₁ ≤ r by omega))
            have h2 : min (r : ℝ) (s₂ : ℝ) = (s₂ : ℝ) :=
                min_eq_right (by exact_mod_cast (show s₂ ≤ r by omega))
            rw [h1, h2]
            have hle : (s₁ : ℝ) + (s₂ : ℝ) ≤ (r : ℝ) := by
              exact_mod_cast (show s₁ + s₂ ≤ r by omega)
            exact max_eq_left (by linarith)
          simp [hr, hg0, ih]
    exact hgen μ.rowLens
  have hν_sum : ((μ.rowLens.filter (· ≤ M)).map fun r : ℕ => gPlus (r : ℝ) (s₁ : ℝ) (s₂ : ℝ)).sum =
      ∑ i : Fin ell_ν, ((min (ν.rowLen i.val) s₁ : ℝ) +
          (min (ν.rowLen i.val) s₂ : ℝ) - (ν.rowLen i.val : ℝ)) := by
    have hofFn : (∑ i : Fin ell_ν, ((min (ν.rowLen i.val) s₁ : ℝ) +
        (min (ν.rowLen i.val) s₂ : ℝ) - (ν.rowLen i.val : ℝ))) =
        (List.ofFn fun i : Fin ell_ν => ((min (ν.rowLen i.val) s₁ : ℝ) +
            (min (ν.rowLen i.val) s₂ : ℝ) - (ν.rowLen i.val : ℝ))).sum :=
      List.sum_ofFn.symm
    rw [← hrl_ν, hofFn]
    have hlen_eq : (ν.rowLens.map fun r : ℕ => gPlus (r : ℝ) (s₁ : ℝ) (s₂ : ℝ)).length =
        (List.ofFn fun i : Fin ell_ν => ((min (ν.rowLen i.val) s₁ : ℝ) +
            (min (ν.rowLen i.val) s₂ : ℝ) - (ν.rowLen i.val : ℝ))).length := by
      rw [List.length_map, List.length_ofFn, ν.length_rowLens, ← hell_ν]
    refine congrArg List.sum (List.ext_getElem hlen_eq fun i h1 h2 => ?_)
    simp only [List.getElem_map, List.getElem_ofFn]
    have hi_len : i < ν.rowLens.length := by rwa [List.length_map] at h1
    rw [ν.get_rowLens (h := hi_len)]
    have hr_le_M : ν.rowLen i ≤ M := by
      have hmem : ν.rowLen i ∈ μ.rowLens.filter (· ≤ M) := by
        rw [← hrl_ν, ← ν.get_rowLens (h := hi_len)]; exact List.getElem_mem hi_len
      exact of_decide_eq_true (List.mem_filter.mp hmem).2
    have hnonneg : (ν.rowLen i : ℕ) ≤ min (ν.rowLen i) s₁ + min (ν.rowLen i) s₂ := by omega
    unfold gPlus
    have hmin1 : min (ν.rowLen i : ℝ) (s₁ : ℝ) = ((min (ν.rowLen i) s₁ : ℕ) : ℝ) := by
      exact_mod_cast rfl
    have hmin2 : min (ν.rowLen i : ℝ) (s₂ : ℝ) = ((min (ν.rowLen i) s₂ : ℕ) : ℝ) := by
      exact_mod_cast rfl
    rw [hmin1, hmin2, max_eq_right]
    have hnn : ((ν.rowLen i : ℕ) : ℝ) ≤
        ((min (ν.rowLen i) s₁ : ℕ) : ℝ) + ((min (ν.rowLen i) s₂ : ℕ) : ℝ) := by
      exact_mod_cast hnonneg
    linarith
  unfold rectWidePhi
  rw [hsum_list, hfilt_sum, hν_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have htwo_real : (∑ i : Fin ell_ν, ((min (ν.rowLen i.val) s₁ : ℕ) : ℝ)) +
      (∑ i : Fin ell_ν, ((min (ν.rowLen i.val) s₂ : ℕ) : ℝ)) ≤
      (∑ i : Fin ell_ν, ((ν.rowLen i.val : ℕ) : ℝ)) + (s₁ : ℝ) * (s₂ : ℝ) := by
    exact_mod_cast htwo
  simp_rw [Nat.cast_min] at htwo_real
  linarith

/-- **Proposition A3 (Closed-Form `C(q+1, 2)`-Inequality Characterization of Wideness):**
For EVERY Young diagram `μ` (`q ≥ 1` arbitrary), the four conditions
`(1) IsWide μ`, `(2) IsSuffixWide μ`, `(3) IsContinuousRectWide μ`, and
`(4) IsQuadraticClosedFormWide μ` are equivalent.
(Credits: `(1) ↔ (2)` Chow–Fan–Goemans–Vondrák 2003; quadratic checks Allsop–Kotlar–Wanless
`arXiv:2511.10548` Thms 6–7, Cor. 8; `(2) → (3)` Petkov 2026 Thm 3.1; converse `(3) → (1)`
and case-split-free closed form `(4)` proved here.) -/
theorem wideness_quadratic_closed_form_equiv (μ : YoungDiagram) :
    (IsWide μ ↔ IsSuffixWide μ) ∧
    (IsSuffixWide μ ↔ IsContinuousRectWide μ) ∧
    (IsContinuousRectWide μ ↔ IsQuadraticClosedFormWide μ) := by
  have h12 : IsWide μ → IsSuffixWide μ := IsWide.isSuffixWide
  have h24 : IsSuffixWide μ → IsQuadraticClosedFormWide μ := by
    intro hSW s₁ hs₁ s₂ hs₂ _hs21
    have hs1_pos : 0 < s₁ := μ.pos_of_mem_rowLens s₁ hs₁
    have hs2_pos : 0 < s₂ := μ.pos_of_mem_rowLens s₂ hs₂
    let M : ℕ := s₁ + s₂ - 1
    have hsort : (μ.rowLens.filter (· ≤ M)).SortedGE :=
      List.sortedGE_iff_pairwise.mpr
        ((List.sortedGE_iff_pairwise.mp μ.rowLens_sorted).sublist List.filter_sublist)
    have hpos_filt : ∀ x ∈ μ.rowLens.filter (· ≤ M), 0 < x := fun x hx =>
      μ.pos_of_mem_rowLens x (List.mem_of_mem_filter hx)
    have hrl_ν : (YoungDiagram.ofRowLens (μ.rowLens.filter (· ≤ M)) hsort).rowLens =
        μ.rowLens.filter (· ≤ M) :=
      YoungDiagram.rowLens_ofRowLens_eq_self hpos_filt
    exact suffix_dom_to_rectWidePhi_le μ (YoungDiagram.ofRowLens (μ.rowLens.filter (· ≤ M)) hsort)
      s₁ s₂ M _ rfl hs1_pos hs2_pos hrl_ν rfl (hSW M)
  have h43 : IsQuadraticClosedFormWide μ → IsContinuousRectWide μ := by
    intro hQ a b ha hb
    have hfor_s1 : ∀ s₁ ∈ μ.rowLens, rectWidePhi μ (s₁ : ℝ) b ≤ 0 := by
      intro s₁ hs₁
      rw [rectWidePhi_symm]
      apply rectWidePhi_le_zero_of_nodes μ (s₁ : ℝ) (Nat.cast_nonneg s₁)
      · intro s₂ hs₂
        by_cases hle : s₂ ≤ s₁
        · rw [rectWidePhi_symm]; exact hQ s₁ hs₁ s₂ hs₂ hle
        · exact hQ s₂ hs₂ s₁ hs₁ (Nat.le_of_not_le hle)
      · exact hb
    exact rectWidePhi_le_zero_of_nodes μ b hb hfor_s1 a ha
  have h31 : IsContinuousRectWide μ → IsWide μ := by
    intro hCR w hw hsort a
    let ν := YoungDiagram.ofRowLens w hsort
    have hpos_w : ∀ x ∈ w, 0 < x := fun x hx => μ.pos_of_mem_rowLens x (hw.subset hx)
    have hrl_ν : ν.rowLens = w := YoungDiagram.rowLens_ofRowLens_eq_self hpos_w
    have hlen_ν : ν.colLen 0 = w.length := by rw [← ν.length_rowLens, hrl_ν]
    have hlhs : ∑ j ∈ Finset.range a, ν.transpose.rowLen j =
        ∑ i ∈ Finset.range w.length, min (ν.rowLen i) a := by
      simp_rw [YoungDiagram.rowLen_transpose]
      rw [sum_colLen_eq_sum_min_rowLen, hlen_ν]
    rw [hlhs]
    by_cases ha_big : w.length < a
    · calc ∑ i ∈ Finset.range w.length, min (ν.rowLen i) a
          ≤ ∑ i ∈ Finset.range w.length, ν.rowLen i :=
              Finset.sum_le_sum fun i _ => Nat.min_le_left _ _
        _ ≤ ∑ i ∈ Finset.range a, ν.rowLen i :=
            Finset.sum_le_sum_of_subset (Finset.range_mono (le_of_lt ha_big))
    · have ha_le : a ≤ w.length := Nat.le_of_not_lt ha_big
      by_cases ha0 : a = 0
      · subst ha0; simp
      let b : ℕ := ν.rowLen (a - 1)
      have hsplit : ∑ i ∈ Finset.range w.length, (min (ν.rowLen i) a : ℝ) -
          ∑ i ∈ Finset.range a, (ν.rowLen i : ℝ) ≤
          (∑ i ∈ Finset.range w.length, gPlus (ν.rowLen i : ℝ) (a : ℝ) (b : ℝ)) -
              (a : ℝ) * (b : ℝ) := by
        have hpart1 : ∑ i ∈ Finset.range w.length, (min (ν.rowLen i) a : ℝ) =
            (∑ i ∈ Finset.range a, (min (ν.rowLen i) a : ℝ)) +
            ∑ i ∈ (Finset.range w.length).filter (fun i => a ≤ i), (min (ν.rowLen i) a : ℝ) := by
          have h := (Finset.sum_filter_add_sum_filter_not (Finset.range w.length) (fun i => i < a)
            (fun i => (min (ν.rowLen i) a : ℝ))).symm
          have hlt_eq : (Finset.range w.length).filter (fun i => i < a) = Finset.range a := by
            ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
          have hge_eq : (Finset.range w.length).filter (fun i => ¬ i < a) =
              (Finset.range w.length).filter (fun i => a ≤ i) := by
            ext i; simp
          rw [hlt_eq, hge_eq] at h; exact h
        have hpart2 : ∑ i ∈ Finset.range w.length, gPlus (ν.rowLen i : ℝ) (a : ℝ) (b : ℝ) =
            (∑ i ∈ Finset.range a, gPlus (ν.rowLen i : ℝ) (a : ℝ) (b : ℝ)) +
            ∑ i ∈ (Finset.range w.length).filter (fun i => a ≤
                i), gPlus (ν.rowLen i : ℝ) (a : ℝ) (b : ℝ) := by
          have h := (Finset.sum_filter_add_sum_filter_not (Finset.range w.length) (fun i => i < a)
            (fun i => gPlus (ν.rowLen i : ℝ) (a : ℝ) (b : ℝ))).symm
          have hlt_eq : (Finset.range w.length).filter (fun i => i < a) = Finset.range a := by
            ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
          have hge_eq : (Finset.range w.length).filter (fun i => ¬ i < a) =
              (Finset.range w.length).filter (fun i => a ≤ i) := by
            ext i; simp
          rw [hlt_eq, hge_eq] at h; exact h
        have htop : ∑ i ∈ Finset.range a, ((min (ν.rowLen i) a : ℝ) - (ν.rowLen i : ℝ)) ≤
            (∑ i ∈ Finset.range a, gPlus (ν.rowLen i : ℝ) (a : ℝ) (b : ℝ)) - (a : ℝ) * (b : ℝ) := by
          have hab_sum : (a : ℝ) * (b : ℝ) = ∑ _i ∈ Finset.range a, (b : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          rw [hab_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_le_sum fun i hi => ?_
          have hia : i ≤ a - 1 := by rw [Finset.mem_range] at hi; omega
          have hble : b ≤ ν.rowLen i := rowLen_le_of_le ν hia
          unfold gPlus
          have hm1 : min (ν.rowLen i : ℝ) (a : ℝ) = ((min (ν.rowLen i) a : ℕ) : ℝ) := by
            exact_mod_cast rfl
          have hm2 : min (ν.rowLen i : ℝ) (b : ℝ) = (b : ℝ) := min_eq_right (by exact_mod_cast hble)
          rw [hm1, hm2]
          have hmax : ((min (ν.rowLen i) a : ℕ) : ℝ) + (b : ℝ) - (ν.rowLen i : ℝ) ≤
              max 0 (((min (ν.rowLen i) a : ℕ) : ℝ) + (b : ℝ) - (ν.rowLen i : ℝ)) :=
                  le_max_right _ _
          linarith
        have hbot : ∑ i ∈ (Finset.range w.length).filter (fun i => a ≤
            i), (min (ν.rowLen i) a : ℝ) ≤
            ∑ i ∈ (Finset.range w.length).filter (fun i => a ≤
                i), gPlus (ν.rowLen i : ℝ) (a : ℝ) (b : ℝ) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hai : a - 1 ≤ i := by have := (Finset.mem_filter.mp hi).2; omega
          have hle_b : ν.rowLen i ≤ b := rowLen_le_of_le ν hai
          unfold gPlus
          have hm1 : min (ν.rowLen i : ℝ) (a : ℝ) = ((min (ν.rowLen i) a : ℕ) : ℝ) := by
            exact_mod_cast rfl
          have hm2 : min (ν.rowLen i : ℝ) (b : ℝ) = (ν.rowLen i : ℝ) :=
              min_eq_left (by exact_mod_cast hle_b)
          rw [hm1, hm2]
          have hmax : ((min (ν.rowLen i) a : ℕ) : ℝ) + (ν.rowLen i : ℝ) - (ν.rowLen i : ℝ) ≤
              max 0 (((min (ν.rowLen i) a : ℕ) : ℝ) + (ν.rowLen i : ℝ) - (ν.rowLen i : ℝ)) :=
                  le_max_right _ _
          linarith
        rw [Finset.sum_sub_distrib] at htop
        linarith
      have hsub_g : ∑ i ∈ Finset.range w.length, gPlus (ν.rowLen i : ℝ) (a : ℝ) (b : ℝ) ≤
          ∑ i ∈ Finset.range (μ.colLen 0), gPlus (μ.rowLen i : ℝ) (a : ℝ) (b : ℝ) := by
        have hw_sum : ∑ i ∈ Finset.range w.length, gPlus (ν.rowLen i : ℝ) (a : ℝ) (b : ℝ) =
            (w.map fun r : ℕ => gPlus (r : ℝ) (a : ℝ) (b : ℝ)).sum := by
          rw [← Fin.sum_univ_eq_sum_range, ← List.sum_ofFn]
          refine congrArg List.sum (List.ext_getElem (by simp) fun i h1 h2 => ?_)
          simp only [List.getElem_ofFn, List.getElem_map]
          have hi : i < w.length := by simpa using h2
          rw [YoungDiagram.rowLen_ofRowLens ⟨i, hi⟩]
          rfl
        have hμ_sum : ∑ i ∈ Finset.range (μ.colLen 0), gPlus (μ.rowLen i : ℝ) (a : ℝ) (b : ℝ) =
            (μ.rowLens.map fun r : ℕ => gPlus (r : ℝ) (a : ℝ) (b : ℝ)).sum := by
          rw [← μ.length_rowLens, ← Fin.sum_univ_eq_sum_range, ← List.sum_ofFn]
          refine congrArg List.sum (List.ext_getElem (by simp) fun i h1 h2 => ?_)
          simp only [List.getElem_ofFn, List.getElem_map]
          rw [μ.get_rowLens (h := by simpa using h2)]
        rw [hw_sum, hμ_sum]
        have hsub_list : ∀ {l₁ l₂ : List ℕ}, l₁.Sublist l₂ →
            (l₁.map fun r : ℕ => gPlus (r : ℝ) (a : ℝ) (b : ℝ)).sum ≤
            (l₂.map fun r : ℕ => gPlus (r : ℝ) (a : ℝ) (b : ℝ)).sum := by
          intro l₁ l₂ hsl
          induction hsl with
          | slnil => exact le_rfl
          | cons r _ ih =>
            simp only [List.map_cons, List.sum_cons]
            have hnn : 0 ≤ gPlus (r : ℝ) (a : ℝ) (b : ℝ) := le_max_left _ _
            linarith
          | cons_cons r _ ih =>
            simp only [List.map_cons, List.sum_cons]
            linarith
        exact hsub_list hw
      have hphi := hCR (a : ℝ) (b : ℝ) (Nat.cast_nonneg a) (Nat.cast_nonneg b)
      unfold rectWidePhi at hphi
      have hreal : (∑ i ∈ Finset.range w.length, ((min (ν.rowLen i) a : ℕ) : ℝ)) ≤
          ∑ i ∈ Finset.range a, ((ν.rowLen i : ℕ) : ℝ) := by
        simp_rw [Nat.cast_min]
        linarith
      exact_mod_cast hreal
  exact ⟨⟨h12, fun h => h31 (h43 (h24 h))⟩, ⟨fun h => h43 (h24 h), fun h => h12 (h31 h)⟩,
    ⟨fun h => h24 (h12 (h31 h)), h43⟩⟩

-- ============================================================================
-- SECTION 7: CONCRETE q ≥ 6 WITNESSES BEYOND WU–PENG (DEC 5, 2026) q ≤ 5 BARRIER
-- ============================================================================

private lemma colLen0_ofRowLens (w : List ℕ) (hw : w.SortedGE) (hpos : ∀ x ∈ w, 0 < x) :
    (YoungDiagram.ofRowLens w hw).colLen 0 = w.length := by
  rw [← (YoungDiagram.ofRowLens w hw).length_rowLens, YoungDiagram.rowLens_ofRowLens_eq_self hpos]

private lemma colLen_ofRowLens_eq_countP (w : List ℕ) (hw : w.SortedGE) (j : ℕ) :
    (YoungDiagram.ofRowLens w hw).colLen j = w.countP (fun r => decide (j < r)) := by
  have hmem : ∀ i, i < (YoungDiagram.ofRowLens w hw).colLen j ↔ j < w.getD i 0 := fun i => by
    rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen, rowLen_ofRowLens_eq_getD]
  have hle_len : (YoungDiagram.ofRowLens w hw).colLen j ≤ w.length := by
    by_contra hgt
    have hlt : w.length < (YoungDiagram.ofRowLens w hw).colLen j := Nat.lt_of_not_ge hgt
    have h1 := (hmem w.length).mp hlt
    simp [List.getD_eq_getElem?_getD] at h1
  have hcard : (Finset.range ((YoungDiagram.ofRowLens w hw).colLen j)).card =
      ((Finset.range w.length).filter fun i => j < w.getD i 0).card := by
    congr 1; ext i
    simp only [Finset.mem_range, Finset.mem_filter]
    constructor
    · intro hi; exact ⟨lt_of_lt_of_le hi hle_len, (hmem i).mp hi⟩
    · rintro ⟨_, hlt⟩; exact (hmem i).mpr hlt
  rw [Finset.card_range] at hcard
  rw [hcard]
  clear hmem hle_len hcard hw
  induction w with
  | nil => simp
  | cons a rest ih =>
    simp only [List.length_cons, List.countP_cons]
    have hsplit : (Finset.range (rest.length + 1)).filter (fun i => j < (a :: rest).getD i 0) =
        (if j < a then {0} else ∅) ∪
          ((Finset.range rest.length).filter (fun i => j < rest.getD i 0)).image Nat.succ := by
      ext i
      cases i with
      | zero => by_cases h : j < a <;> simp [h]
      | succ i' =>
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
        have hnot0 : i' + 1 ∉ (if j < a then ({0} : Finset ℕ) else ∅) := by split_ifs <;> simp
        simp only [hnot0, false_or, Nat.succ_eq_add_one, Nat.add_right_cancel_iff, exists_eq_right,
          Nat.add_lt_add_iff_right, List.getD_cons_succ]
    rw [hsplit, Finset.card_union_of_disjoint,
        Finset.card_image_of_injective _ Nat.succ_injective, ih]
    · by_cases h : j < a <;> simp [h, Nat.add_comm]
    · rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp hx2 with ⟨i, _, rfl⟩
      split_ifs at hx1 <;> simp at hx1

theorem witness_q6_beyond_vlach :
    distinctRowLengths shapeQ6BeyondVlach = 6 ∧
    IsHalfBounded shapeQ6BeyondVlach ∧
    Dominates shapeQ6BeyondVlach shapeQ6BeyondVlach.transpose ∧
    IsLatin shapeQ6BeyondVlach ∧
    SimpleGraph.CDSColorable (YoungDiagram.toSimpleGraph shapeQ6BeyondVlach) := by
  have hpos : ∀ x ∈ ([10, 9, 8, 7, 6, 5, 5] : List ℕ), 0 < x := by decide
  have hrl : shapeQ6BeyondVlach.rowLens = [10, 9, 8, 7, 6, 5, 5] :=
    YoungDiagram.rowLens_ofRowLens_eq_self hpos
  have hq : distinctRowLengths shapeQ6BeyondVlach = 6 := by
    unfold distinctRowLengths; rw [hrl]; decide
  have hcol0 : shapeQ6BeyondVlach.colLen 0 = 7 :=
    colLen0_ofRowLens [10, 9, 8, 7, 6, 5, 5] (by decide) hpos
  have hhalf : IsHalfBounded shapeQ6BeyondVlach := by
    rw [isHalfBounded_iff_last _ (by rw [hcol0]; omega), hcol0]
    simp only [shapeQ6BeyondVlach, rowLen_ofRowLens_eq_getD]
    decide
  have hdom : Dominates shapeQ6BeyondVlach shapeQ6BeyondVlach.transpose := by
    intro a
    simp_rw [YoungDiagram.rowLen_transpose, shapeQ6BeyondVlach,
      colLen_ofRowLens_eq_countP, rowLen_ofRowLens_eq_getD]
    by_cases ha : a ≤ 10
    · interval_cases a <;> decide
    · have hgt : 10 ≤ a := by omega
      have hlhs : ∑ i ∈ Finset.range a, [10, 9, 8, 7, 6, 5, 5].countP (fun r => decide (i < r)) =
          ∑ i ∈ Finset.range 10, [10, 9, 8, 7, 6, 5, 5].countP (fun r => decide (i < r)) := by
        symm; refine Finset.sum_subset (Finset.range_mono hgt) fun i _ hi => ?_
        rw [Finset.mem_range] at hi
        rw [List.countP_eq_zero]; intro x hx
        have hle : x ≤ 10 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega
        simp; omega
      have hrhs : ∑ i ∈ Finset.range 10, [10, 9, 8, 7, 6, 5, 5].getD i 0 ≤
          ∑ i ∈ Finset.range a, [10, 9, 8, 7, 6, 5, 5].getD i 0 :=
        Finset.sum_le_sum_of_subset (Finset.range_mono hgt)
      rw [hlhs]
      exact le_trans (by decide) hrhs
  have hL := half_bounded_isLatin shapeQ6BeyondVlach hdom hhalf
  exact ⟨hq, hhalf, hdom, hL, hL.to_CDSColorable⟩

theorem witness_q7_beyond_vlach :
    distinctRowLengths shapeQ7BeyondVlach = 7 ∧
    IsHalfBounded shapeQ7BeyondVlach ∧
    Dominates shapeQ7BeyondVlach shapeQ7BeyondVlach.transpose ∧
    IsLatin shapeQ7BeyondVlach ∧
    SimpleGraph.CDSColorable (YoungDiagram.toSimpleGraph shapeQ7BeyondVlach) := by
  have hpos : ∀ x ∈ ([12, 11, 10, 9, 8, 7, 6, 6, 6] : List ℕ), 0 < x := by decide
  have hrl : shapeQ7BeyondVlach.rowLens = [12, 11, 10, 9, 8, 7, 6, 6, 6] :=
    YoungDiagram.rowLens_ofRowLens_eq_self hpos
  have hq : distinctRowLengths shapeQ7BeyondVlach = 7 := by
    unfold distinctRowLengths; rw [hrl]; decide
  have hcol0 : shapeQ7BeyondVlach.colLen 0 = 9 :=
    colLen0_ofRowLens [12, 11, 10, 9, 8, 7, 6, 6, 6] (by decide) hpos
  have hhalf : IsHalfBounded shapeQ7BeyondVlach := by
    rw [isHalfBounded_iff_last _ (by rw [hcol0]; omega), hcol0]
    simp only [shapeQ7BeyondVlach, rowLen_ofRowLens_eq_getD]
    decide
  have hdom : Dominates shapeQ7BeyondVlach shapeQ7BeyondVlach.transpose := by
    intro a
    simp_rw [YoungDiagram.rowLen_transpose, shapeQ7BeyondVlach,
      colLen_ofRowLens_eq_countP, rowLen_ofRowLens_eq_getD]
    by_cases ha : a ≤ 12
    · interval_cases a <;> decide
    · have hgt : 12 ≤ a := by omega
      have hlhs : ∑ i ∈ Finset.range a, [12, 11, 10, 9, 8, 7, 6, 6,
          6].countP (fun r => decide (i < r)) =
          ∑ i ∈ Finset.range 12, [12, 11, 10, 9, 8, 7, 6, 6, 6].countP (fun r => decide (i <
              r)) := by
        symm; refine Finset.sum_subset (Finset.range_mono hgt) fun i _ hi => ?_
        rw [Finset.mem_range] at hi
        rw [List.countP_eq_zero]; intro x hx
        have hle : x ≤ 12 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega
        simp; omega
      have hrhs : ∑ i ∈ Finset.range 12, [12, 11, 10, 9, 8, 7, 6, 6, 6].getD i 0 ≤
          ∑ i ∈ Finset.range a, [12, 11, 10, 9, 8, 7, 6, 6, 6].getD i 0 :=
        Finset.sum_le_sum_of_subset (Finset.range_mono hgt)
      rw [hlhs]
      exact le_trans (by decide) hrhs
  have hL := half_bounded_isLatin shapeQ7BeyondVlach hdom hhalf
  exact ⟨hq, hhalf, hdom, hL, hL.to_CDSColorable⟩

end HalfBoundedWPC

end

end Papers.wide_partition_half_bounded
