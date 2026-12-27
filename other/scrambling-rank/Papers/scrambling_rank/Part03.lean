module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "A Sharp Dimension Dichotomy for Rank-Deficiency Bounds under Random Linear
Scrambling",
Hexagon 2612.01050v1 (29 November 2026), https://hexagonmath.org/2612.01050v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/scrambling-rank-lean/tree/8fa88acc21e33ab0ff116648288bb11fc07ecd5a
-/

public import Papers.scrambling_rank.Part02

/-!
# A Sharp Dimension Dichotomy for Rank-Deficiency Bounds under Random Linear Scrambling (Part 3)

Part 3 of 4 of the Lean 4 formalization of Hexagon `2612.01050v1`.
-/

namespace Papers.scrambling_rank

@[expose] public section

namespace SolveAll.LinearScramblingRankDeficiency
open scoped BigOperators Matrix

/-- Core `s = 2` block-peeling induction (Route B): for every `m ≥ 1`, every `r`, and every
`K₁, W ∈ 𝔽₂^{r × m}` with `W` row-injective,
  `#{(L, U) ∈ L_m × U_m : K₁ * L = W * U} ≤ 2 ^ ((m - r) * (m - 1))`. -/
theorem card_lu_solutions_le : ∀ m : ℕ, 1 ≤ m →
    ∀ (r : ℕ) (K₁ W : Matrix (Fin r) (Fin m) (ZMod 2)), RowInj W →
      Fintype.card { p : Scrambler m m × UnitUpper m // K₁ * p.1.val = W * p.2.val } ≤
        2 ^ ((m - r) * (m - 1)) := by
  intro m hm
  refine Nat.le_induction ?base ?step m hm
  case base =>
    intro r K₁ W _
    have hcard_tot : Fintype.card (Scrambler 1 1 × UnitUpper 1) = 1 := by
      rw [Fintype.card_prod, ← Fintype.card_congr (unitLowerEquivUpper 1)]
      simpa using card_scrambler_sq_mul_self 1
    calc Fintype.card { p : Scrambler 1 1 × UnitUpper 1 // K₁ * p.1.val = W * p.2.val }
        ≤ Fintype.card (Scrambler 1 1 × UnitUpper 1) := Fintype.card_subtype_le _
      _ = 1 := hcard_tot
      _ = 2 ^ ((1 - r) * (1 - 1)) := by simp
  case step =>
    intro m hm ih r K₁ W hW
    by_cases hne : Nonempty { p : Scrambler (m + 1) (m + 1) × UnitUpper (m + 1) //
        K₁ * p.1.val = W * p.2.val }
    swap
    · rw [Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hne)]
      exact Nat.zero_le _
    rcases hne with ⟨⟨⟨L₀, U₀⟩, hLU₀⟩⟩
    let K₁' : Matrix (Fin r) (Fin m) (ZMod 2) := Matrix.of fun i j => K₁ i j.castSucc
    let c₁ : Fin r → ZMod 2 := fun i => K₁ i (Fin.last m)
    let W' : Matrix (Fin r) (Fin m) (ZMod 2) := Matrix.of fun i j => W i j.castSucc
    let c₂ : Fin r → ZMod 2 := fun i => W i (Fin.last m)
    -- Split into Case 1 (`c₁ = 0`) and Case 2 (`c₁ ≠ 0`)
    by_cases hc₁ : c₁ = 0
    · -- Case 1: `c₁ = 0`
      -- Prove `RowInj W'` from existence of `(L₀, U₀)`
      let u₀ : Fin m → ZMod 2 := (unitUpperSnoc m U₀).2
      have hu₀ : W' *ᵥ u₀ = c₂ := by
        ext i
        have hcol := congrFun (congrFun hLU₀ i) (Fin.last m)
        have hL0 : (K₁ * L₀.val) i (Fin.last m) = 0 := by
          have := mul_unitLowerSnoc_last K₁ (unitLowerSnoc m L₀).1 (unitLowerSnoc m L₀).2 i
          rw [(unitLowerSnoc m).symm_apply_apply L₀] at this
          rw [this]
          exact congrFun hc₁ i
        have hU0 : (W * U₀.val) i (Fin.last m) = (W' *ᵥ u₀) i + c₂ i := by
          have := mul_unitUpperSnoc_last W (unitUpperSnoc m U₀).1 (unitUpperSnoc m U₀).2 i
          rwa [(unitUpperSnoc m).symm_apply_apply U₀] at this
        rw [hL0, hU0] at hcol
        exact (zmod2_add_eq_zero_iff _ _).mp hcol.symm
      have hW' : RowInj W' := by
        intro z₁ z₂ hz
        have hdiff : (z₁ + z₂) ᵥ* W' = 0 := by
          ext j
          have h1 : (z₁ ᵥ* W') j = (z₂ ᵥ* W') j := congrFun hz j
          simp only [Matrix.add_vecMul, Pi.add_apply, Pi.zero_apply]
          exact (zmod2_add_eq_zero_iff _ _).mpr h1
        have hlast : dotProduct (z₁ + z₂) c₂ = 0 := by
          rw [← hu₀, ← dotProduct_vecMul_eq, hdiff, zero_dotProduct]
        have hfull : (z₁ + z₂) ᵥ* W = 0 := by
          ext j
          refine Fin.lastCases ?_ ?_ j
          · exact hlast
          · intro k
            exact congrFun hdiff k
        have hz0 : z₁ + z₂ = 0 := hW (by dsimp only; rw [hfull, Matrix.zero_vecMul])
        ext i
        exact (zmod2_add_eq_zero_iff _ _).mp (congrFun hz0 i)
      have hr_le : r ≤ m := rowInj_le hW'
      -- Inject solutions into `{(L', U') // K₁' * L' = W' * U'} × {u // W' *ᵥ u = c₂} × (Fin m →
      -- ZMod 2)`
      let φ : { p : Scrambler (m + 1) (m + 1) × UnitUpper (m + 1) // K₁ * p.1.val = W * p.2.val } →
          { q : Scrambler m m × UnitUpper m // K₁' * q.1.val = W' * q.2.val } ×
          { u : Fin m → ZMod 2 // W' *ᵥ u = c₂ } ×
          (Fin m → ZMod 2) :=
        fun ⟨⟨L, U⟩, hLU⟩ =>
          let L' := (unitLowerSnoc m L).1
          let ℓ := (unitLowerSnoc m L).2
          let U' := (unitUpperSnoc m U).1
          let u := (unitUpperSnoc m U).2
          (⟨(L', U'), by
              ext i j
              have hij := congrFun (congrFun hLU i) j.castSucc
              have hL' : (K₁ * L.val) i j.castSucc = (K₁' * L'.val) i j := by
                have := mul_unitLowerSnoc_castSucc K₁ L' ℓ i j
                rw [(unitLowerSnoc m).symm_apply_apply L] at this
                have hc0 : K₁ i (Fin.last m) = 0 := congrFun hc₁ i
                simpa [K₁', hc0] using this
              have hU' : (W * U.val) i j.castSucc = (W' * U'.val) i j := by
                have := mul_unitUpperSnoc_castSucc W U' u i j
                rwa [(unitUpperSnoc m).symm_apply_apply U] at this
              rw [← hL', ← hU']
              exact hij⟩,
           ⟨u, by
              ext i
              have hcol := congrFun (congrFun hLU i) (Fin.last m)
              have hL0 : (K₁ * L.val) i (Fin.last m) = 0 := by
                have := mul_unitLowerSnoc_last K₁ L' ℓ i
                rw [(unitLowerSnoc m).symm_apply_apply L] at this
                rw [this]; exact congrFun hc₁ i
              have hU0 : (W * U.val) i (Fin.last m) = (W' *ᵥ u) i + c₂ i := by
                have := mul_unitUpperSnoc_last W U' u i
                rwa [(unitUpperSnoc m).symm_apply_apply U] at this
              rw [hL0, hU0] at hcol
              exact (zmod2_add_eq_zero_iff _ _).mp hcol.symm⟩,
           ℓ)
      have hφ_inj : Function.Injective φ := by
        rintro ⟨⟨L₁, U₁⟩, h₁⟩ ⟨⟨L₂, U₂⟩, h₂⟩ heq
        have hLU' : ((unitLowerSnoc m L₁).1, (unitUpperSnoc m U₁).1) =
            ((unitLowerSnoc m L₂).1, (unitUpperSnoc m U₂).1) :=
          congrArg (fun x => x.1.val) heq
        have hu' : (unitUpperSnoc m U₁).2 = (unitUpperSnoc m U₂).2 :=
          congrArg (fun x => x.2.1.val) heq
        have hℓ' : (unitLowerSnoc m L₁).2 = (unitLowerSnoc m L₂).2 :=
          congrArg (fun x => x.2.2) heq
        have hL'_eq : (unitLowerSnoc m L₁).1 = (unitLowerSnoc m L₂).1 :=
          congrArg (fun x => x.1) hLU'
        have hU'_eq : (unitUpperSnoc m U₁).1 = (unitUpperSnoc m U₂).1 :=
          congrArg (fun x => x.2) hLU'
        have hL : L₁ = L₂ := (unitLowerSnoc m).injective (Prod.ext hL'_eq hℓ')
        have hU : U₁ = U₂ := (unitUpperSnoc m).injective (Prod.ext hU'_eq hu')
        exact Subtype.ext (Prod.ext hL hU)
      calc Fintype.card { p : Scrambler (m + 1) (m + 1) × UnitUpper (m + 1) // K₁ * p.1.val =
        W * p.2.val }
          ≤ Fintype.card ({ q : Scrambler m m × UnitUpper m // K₁' * q.1.val = W' * q.2.val } ×
              { u : Fin m → ZMod 2 // W' *ᵥ u = c₂ } × (Fin m → ZMod 2)) :=
            Fintype.card_le_of_injective φ hφ_inj
        _ = Fintype.card { q : Scrambler m m × UnitUpper m // K₁' * q.1.val = W' * q.2.val } *
              (Fintype.card { u : Fin m → ZMod 2 // W' *ᵥ u = c₂ } *
               Fintype.card (Fin m → ZMod 2)) := by
            rw [Fintype.card_prod, Fintype.card_prod]
        _ ≤ 2 ^ ((m - r) * (m - 1)) * (2 ^ (m - r) * 2 ^ m) := by
            have h1 := ih r K₁' W' hW'
            have h2 := card_mulVec_eq_of_rowInj hW' c₂
            have h3 : Fintype.card (Fin m → ZMod 2) = 2 ^ m := by
              rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
            rw [h2, h3]
            exact Nat.mul_le_mul_right _ h1
        _ = 2 ^ ((m + 1 - r) * (m + 1 - 1)) := by
            rw [← pow_add, ← pow_add]
            congr 1
            have hsub : m + 1 - r = (m - r) + 1 := by omega
            have hsub1 : m + 1 - 1 = m := by omega
            rw [hsub, hsub1]
            cases m with
            | zero => omega
            | succ k =>
              simp only [Nat.add_sub_cancel]
              ring
    · -- Case 2: `c₁ ≠ 0`
      have hex : ∃ i₀ : Fin r, c₁ i₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hc₁ (funext hall)
      obtain ⟨i₀, hi₀_ne⟩ := hex
      have hi₀ : c₁ i₀ = 1 := (zmod2_ne_zero_iff _).mp hi₀_ne
      have hr_pos : 0 < r := Fin.pos i₀
      obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr_pos)
      -- Row-eliminate `c₁` using row `i₀`
      let K₁_new : Matrix (Fin (r' + 1)) (Fin (m + 1)) (ZMod 2) :=
        Matrix.of fun i j => if i = i₀ then K₁ i₀ j else K₁ i j + c₁ i * K₁ i₀ j
      let W_new : Matrix (Fin (r' + 1)) (Fin (m + 1)) (ZMod 2) :=
        Matrix.of fun i j => if i = i₀ then W i₀ j else W i j + c₁ i * W i₀ j
      have hsol_iff : ∀ (L : Scrambler (m + 1) (m + 1)) (U : UnitUpper (m + 1)),
          K₁ * L.val = W * U.val → K₁_new * L.val = W_new * U.val := by
        intro L U hLU
        ext i j
        simp only [Matrix.mul_apply, K₁_new, W_new, Matrix.of_apply]
        by_cases hi : i = i₀
        · subst hi
          simp only [↓reduceIte]
          exact congrFun (congrFun hLU i) j
        · simp only [ite_eq_right hi, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
          have h1 : ∑ x : Fin (m + 1), K₁ i x * L.val x j = ∑ x : Fin (m + 1), W i x * U.val x j :=
            congrFun (congrFun hLU i) j
          have h2 : ∑ x : Fin (m + 1), K₁ i₀ x * L.val x j = ∑ x : Fin (m + 1),
            W i₀ x * U.val x j :=
            congrFun (congrFun hLU i₀) j
          rw [h1, h2]
      have hW_new : RowInj W_new := by
        intro z₁ z₂ hz
        let z : Fin (r' + 1) → ZMod 2 := z₁ + z₂
        have hz_eq : z ᵥ* W_new = 0 := by
          ext j
          have h1 : (z₁ ᵥ* W_new) j = (z₂ ᵥ* W_new) j := congrFun hz j
          simp only [z, Matrix.add_vecMul, Pi.add_apply, Pi.zero_apply]
          exact (zmod2_add_eq_zero_iff _ _).mpr h1
        let z' : Fin (r' + 1) → ZMod 2 := fun i =>
          if i = i₀ then z i₀ + ∑ k ∈ Finset.univ.erase i₀, z k * c₁ k else z i
        have hz'W : z' ᵥ* W = 0 := by
          ext j
          have h0 := congrFun hz_eq j
          simp only [Matrix.vecMul, dotProduct, W_new, Matrix.of_apply, Pi.zero_apply] at h0 ⊢
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at h0 ⊢
          have hrest_z' : ∑ k ∈ Finset.univ.erase i₀, z' k * W k j =
              ∑ k ∈ Finset.univ.erase i₀, z k * W k j := by
            refine Finset.sum_congr rfl fun k hk => ?_
            simp [z', (Finset.mem_erase.mp hk).1]
          have hrest_0 : ∑ k ∈ Finset.univ.erase i₀,
            z k * (if k = i₀ then W i₀ j else W k j + c₁ k * W i₀ j) =
              (∑ k ∈ Finset.univ.erase i₀, z k * W k j) +
              (∑ k ∈ Finset.univ.erase i₀, z k * c₁ k) * W i₀ j := by
            rw [Finset.sum_mul, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k hk => ?_
            simp only [ite_eq_right (Finset.mem_erase.mp hk).1]
            ring
          simp only [↓reduceIte] at h0
          rw [hrest_0] at h0
          rw [hrest_z']
          simp only [z', ↓reduceIte]
          calc (z i₀ + ∑ k ∈ Finset.univ.erase i₀, z k * c₁ k) * W i₀ j +
                ∑ k ∈ Finset.univ.erase i₀, z k * W k j
              = z i₀ * W i₀ j + (∑ k ∈ Finset.univ.erase i₀, z k * W k j +
                (∑ k ∈ Finset.univ.erase i₀, z k * c₁ k) * W i₀ j) := by ring
            _ = 0 := h0
        have hz'0 : z' = 0 := hW (by dsimp only; rw [hz'W, Matrix.zero_vecMul])
        have hz_ne0 : ∀ k, k ≠ i₀ → z k = 0 := by
          intro k hk
          have := congrFun hz'0 k
          simpa [z', hk] using this
        have hz_i0 : z i₀ = 0 := by
          have h1 := congrFun hz'0 i₀
          simp only [z', ↓reduceIte, Pi.zero_apply] at h1
          have hsum0 : ∑ k ∈ Finset.univ.erase i₀, z k * c₁ k = 0 := by
            apply Finset.sum_eq_zero
            intro k hk
            rw [hz_ne0 k (Finset.mem_erase.mp hk).1, zero_mul]
          rwa [hsum0, add_zero] at h1
        ext i
        by_cases hi : i = i₀
        · subst hi; exact (zmod2_add_eq_zero_iff _ _).mp hz_i0
        · exact (zmod2_add_eq_zero_iff _ _).mp (hz_ne0 i hi)
      -- Drop row `i₀` via `i₀.succAbove : Fin r' → Fin (r' + 1)`
      let Ktilde : Matrix (Fin r') (Fin m) (ZMod 2) :=
        Matrix.of fun k j => K₁_new (i₀.succAbove k) j.castSucc
      let Wtilde : Matrix (Fin r') (Fin m) (ZMod 2) :=
        Matrix.of fun k j => W_new (i₀.succAbove k) j.castSucc
      let c2tilde : Fin r' → ZMod 2 := fun k => W_new (i₀.succAbove k) (Fin.last m)
      have hc1_new_zero : ∀ k : Fin r', K₁_new (i₀.succAbove k) (Fin.last m) = 0 := by
        intro k
        have hne : i₀.succAbove k ≠ i₀ := Fin.succAbove_ne i₀ k
        simp only [K₁_new, Matrix.of_apply, ite_eq_right hne]
        change c₁ (i₀.succAbove k) + c₁ (i₀.succAbove k) * c₁ i₀ = 0
        rw [hi₀, mul_one, zmod2_add_self]
      have hc1_new_one : K₁_new i₀ (Fin.last m) = 1 := by
        simp only [K₁_new, Matrix.of_apply, ↓reduceIte]
        exact hi₀
      -- Prove `RowInj Wtilde` using `(L₀, U₀)`
      have hLU₀_new : K₁_new * L₀.val = W_new * U₀.val := hsol_iff L₀ U₀ hLU₀
      let u₀ : Fin m → ZMod 2 := (unitUpperSnoc m U₀).2
      have hu₀_tilde : Wtilde *ᵥ u₀ = c2tilde := by
        ext k
        have hcol := congrFun (congrFun hLU₀_new (i₀.succAbove k)) (Fin.last m)
        have hL0 : (K₁_new * L₀.val) (i₀.succAbove k) (Fin.last m) = 0 := by
          have := mul_unitLowerSnoc_last K₁_new (unitLowerSnoc m L₀).1 (unitLowerSnoc m L₀).2
            (i₀.succAbove k)
          rw [(unitLowerSnoc m).symm_apply_apply L₀] at this
          rw [this, hc1_new_zero k]
        have hU0 : (W_new * U₀.val) (i₀.succAbove k) (Fin.last m) = (Wtilde *ᵥ u₀) k + c2tilde k :=
          by
          have := mul_unitUpperSnoc_last W_new (unitUpperSnoc m U₀).1 (unitUpperSnoc m U₀).2
            (i₀.succAbove k)
          rw [(unitUpperSnoc m).symm_apply_apply U₀] at this
          simpa [Wtilde, c2tilde, Matrix.mulVec, dotProduct] using this
        rw [hL0, hU0] at hcol
        exact (zmod2_add_eq_zero_iff _ _).mp hcol.symm
      have hWtilde : RowInj Wtilde := by
        intro z₁ z₂ hz
        let z : Fin r' → ZMod 2 := z₁ + z₂
        have hzW : z ᵥ* Wtilde = 0 := by
          ext j
          have h1 : (z₁ ᵥ* Wtilde) j = (z₂ ᵥ* Wtilde) j := congrFun hz j
          simp only [z, Matrix.add_vecMul, Pi.add_apply, Pi.zero_apply]
          exact (zmod2_add_eq_zero_iff _ _).mpr h1
        have hzc2 : dotProduct z c2tilde = 0 := by
          rw [← hu₀_tilde, ← dotProduct_vecMul_eq, hzW, zero_dotProduct]
        let z_ext' : Fin (r' + 1) → ZMod 2 := fun i =>
          ∑ k : Fin r', if i = i₀.succAbove k then z k else 0
        have hz_ext'_at : ∀ k : Fin r', z_ext' (i₀.succAbove k) = z k := by
          intro k
          dsimp only [z_ext']
          rw [Finset.sum_eq_single k]
          · simp
          · intro k' _ hk'
            have hne : i₀.succAbove k ≠ i₀.succAbove k' := fun h =>
              hk' (Fin.succAbove_right_injective h).symm
            rw [ite_eq_right hne]
          · intro h; exact absurd (Finset.mem_univ k) h
        have hz_ext'_i0 : z_ext' i₀ = 0 := by
          dsimp only [z_ext']
          apply Finset.sum_eq_zero
          intro k _
          rw [ite_eq_right (Fin.succAbove_ne i₀ k).symm]
        have hz_ext'_W : z_ext' ᵥ* W_new = 0 := by
          ext j
          have hsum_eq : (z_ext' ᵥ* W_new) j = ∑ k : Fin r', z k * W_new (i₀.succAbove k) j := by
            simp only [Matrix.vecMul, dotProduct]
            rw [Fin.sum_univ_succAbove _ i₀, hz_ext'_i0, zero_mul, zero_add]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hz_ext'_at k]
          rw [hsum_eq]
          refine Fin.lastCases ?_ ?_ j
          · exact hzc2
          · intro c
            exact congrFun hzW c
        have hz_ext'_0 : z_ext' = 0 := hW_new (by dsimp only; rw [hz_ext'_W, Matrix.zero_vecMul])
        ext k
        have hk0 : z k = 0 := by
          rw [← hz_ext'_at k, hz_ext'_0]; rfl
        exact (zmod2_add_eq_zero_iff _ _).mp hk0
      -- Inject solutions into `{(L', U') // Ktilde * L' = Wtilde * U'} × {u // Wtilde *ᵥ u =
      -- c2tilde}`
      let ψ : { p : Scrambler (m + 1) (m + 1) × UnitUpper (m + 1) // K₁ * p.1.val = W * p.2.val } →
          { q : Scrambler m m × UnitUpper m // Ktilde * q.1.val = Wtilde * q.2.val } ×
          { u : Fin m → ZMod 2 // Wtilde *ᵥ u = c2tilde } :=
        fun ⟨⟨L, U⟩, hLU⟩ =>
          have hLU_new : K₁_new * L.val = W_new * U.val := hsol_iff L U hLU
          let L' := (unitLowerSnoc m L).1
          let ℓ := (unitLowerSnoc m L).2
          let U' := (unitUpperSnoc m U).1
          let u := (unitUpperSnoc m U).2
          (⟨(L', U'), by
              ext k j
              have hkj := congrFun (congrFun hLU_new (i₀.succAbove k)) j.castSucc
              have hL' : (K₁_new * L.val) (i₀.succAbove k) j.castSucc = (Ktilde * L'.val) k j := by
                have := mul_unitLowerSnoc_castSucc K₁_new L' ℓ (i₀.succAbove k) j
                rw [(unitLowerSnoc m).symm_apply_apply L, hc1_new_zero k, zero_mul,
                  add_zero] at this
                simpa [Ktilde, Matrix.mul_apply] using this
              have hU' : (W_new * U.val) (i₀.succAbove k) j.castSucc = (Wtilde * U'.val) k j := by
                have := mul_unitUpperSnoc_castSucc W_new U' u (i₀.succAbove k) j
                rw [(unitUpperSnoc m).symm_apply_apply U] at this
                simpa [Wtilde, Matrix.mul_apply] using this
              rw [← hL', ← hU']
              exact hkj⟩,
           ⟨u, by
              ext k
              have hcol := congrFun (congrFun hLU_new (i₀.succAbove k)) (Fin.last m)
              have hL0 : (K₁_new * L.val) (i₀.succAbove k) (Fin.last m) = 0 := by
                have := mul_unitLowerSnoc_last K₁_new L' ℓ (i₀.succAbove k)
                rw [(unitLowerSnoc m).symm_apply_apply L] at this
                rw [this, hc1_new_zero k]
              have hU0 : (W_new * U.val) (i₀.succAbove k) (Fin.last m) =
                (Wtilde *ᵥ u) k + c2tilde k := by
                have := mul_unitUpperSnoc_last W_new U' u (i₀.succAbove k)
                rw [(unitUpperSnoc m).symm_apply_apply U] at this
                simpa [Wtilde, c2tilde, Matrix.mulVec, dotProduct] using this
              rw [hL0, hU0] at hcol
              exact (zmod2_add_eq_zero_iff _ _).mp hcol.symm⟩)
      have hψ_inj : Function.Injective ψ := by
        rintro ⟨⟨L₁, U₁⟩, h₁⟩ ⟨⟨L₂, U₂⟩, h₂⟩ heq
        have hLU' : ((unitLowerSnoc m L₁).1, (unitUpperSnoc m U₁).1) =
            ((unitLowerSnoc m L₂).1, (unitUpperSnoc m U₂).1) :=
          congrArg (fun x => x.1.val) heq
        have hu' : (unitUpperSnoc m U₁).2 = (unitUpperSnoc m U₂).2 :=
          congrArg (fun x => x.2.val) heq
        have hL'_eq : (unitLowerSnoc m L₁).1 = (unitLowerSnoc m L₂).1 :=
          congrArg (fun x => x.1) hLU'
        have hU'_eq : (unitUpperSnoc m U₁).1 = (unitUpperSnoc m U₂).1 :=
          congrArg (fun x => x.2) hLU'
        -- Row `i₀` uniquely determines `ℓ` from `(L', U')`!
        have hℓ_eq : (unitLowerSnoc m L₁).2 = (unitLowerSnoc m L₂).2 := by
          have h1' := hsol_iff L₁ U₁ h₁
          have h2' := hsol_iff L₂ U₂ h₂
          funext j
          have e1 := congrFun (congrFun h1' i₀) j.castSucc
          have e2 := congrFun (congrFun h2' i₀) j.castSucc
          have hl1 :=
            mul_unitLowerSnoc_castSucc K₁_new (unitLowerSnoc m L₁).1 (unitLowerSnoc m L₁).2 i₀ j
          have hl2 :=
            mul_unitLowerSnoc_castSucc K₁_new (unitLowerSnoc m L₂).1 (unitLowerSnoc m L₂).2 i₀ j
          have hu1 :=
            mul_unitUpperSnoc_castSucc W_new (unitUpperSnoc m U₁).1 (unitUpperSnoc m U₁).2 i₀ j
          have hu2 :=
            mul_unitUpperSnoc_castSucc W_new (unitUpperSnoc m U₂).1 (unitUpperSnoc m U₂).2 i₀ j
          rw [(unitLowerSnoc m).symm_apply_apply L₁, hc1_new_one, one_mul] at hl1
          rw [(unitLowerSnoc m).symm_apply_apply L₂, hc1_new_one, one_mul] at hl2
          rw [(unitUpperSnoc m).symm_apply_apply U₁] at hu1
          rw [(unitUpperSnoc m).symm_apply_apply U₂] at hu2
          rw [hl1, hu1] at e1
          rw [hl2, hu2, ← hL'_eq, ← hU'_eq] at e2
          have hsum := e1.trans e2.symm
          exact add_left_cancel hsum
        have hL : L₁ = L₂ := (unitLowerSnoc m).injective (Prod.ext hL'_eq hℓ_eq)
        have hU : U₁ = U₂ := (unitUpperSnoc m).injective (Prod.ext hU'_eq hu')
        exact Subtype.ext (Prod.ext hL hU)
      have hr'_le : r' ≤ m := rowInj_le hWtilde
      calc Fintype.card { p : Scrambler (m + 1) (m + 1) × UnitUpper (m + 1) // K₁ * p.1.val =
        W * p.2.val }
          ≤ Fintype.card ({ q : Scrambler m m × UnitUpper m // Ktilde * q.1.val =
            Wtilde * q.2.val } ×
              { u : Fin m → ZMod 2 // Wtilde *ᵥ u = c2tilde }) :=
            Fintype.card_le_of_injective ψ hψ_inj
        _ = Fintype.card { q : Scrambler m m × UnitUpper m // Ktilde * q.1.val =
          Wtilde * q.2.val } *
              Fintype.card { u : Fin m → ZMod 2 // Wtilde *ᵥ u = c2tilde } := Fintype.card_prod _ _
        _ ≤ 2 ^ ((m - r') * (m - 1)) * 2 ^ (m - r') := by
            rw [card_mulVec_eq_of_rowInj hWtilde c2tilde]
            exact Nat.mul_le_mul_right _ (ih r' Ktilde Wtilde hWtilde)
        _ = 2 ^ ((m + 1 - (r' + 1)) * (m + 1 - 1)) := by
            rw [← pow_add]
            congr 1
            have hsub1 : m + 1 - (r' + 1) = m - r' := by omega
            have hsub2 : m + 1 - 1 = m := by omega
            rw [hsub1, hsub2]
            cases m with
            | zero => omega
            | succ k =>
              simp only [Nat.add_sub_cancel]
              ring

/-- Exact `s = 2` upper bound for the anti-diagonal pair `(I_m, J_m)` under full `E = ∞`
semantics: `R_{m,r}(I_m, J_m) ≤ min(r, m)` for all `m ≥ 1, r ≥ 1`. -/
theorem rankDeficiency_dim_two_antidiag_le {m r : ℕ} (hm : 1 ≤ m) :
    rankDeficiency (![1, antiDiag m] : Fin 2 → Matrix (Fin m) (Fin m) (ZMod 2)) r ≤
      ((min r m : ℕ) : ℝ) := by
  let G : Fin 2 → Matrix (Fin m) (Fin m) (ZMod 2) := ![1, antiDiag m]
  have hG : ∀ j : Fin 2, IsUnit (G j).det := by
    intro j
    fin_cases j
    · simp [G]
    · exact isUnit_det_antiDiag m
  rw [show ((min r m : ℕ) : ℝ) = (((min r m : ℕ) : ℤ) : ℝ) by norm_num,
      rankDeficiency_le_int_iff (by omega) G ((min r m : ℕ) : ℤ)]
  intro V hV
  refine survivalProb_le_of_truncated_bound G hG (fun k => ((min k m : ℕ) : ℤ))
    (by omega) (fun k => by omega) ?_ r V hV
  intro r' hr' W hW hWh
  rw [← survivalProbAt_eq_survivalProb G W le_rfl hWh]
  unfold survivalProbAt
  -- Identify `Fin 2 → Scrambler m m` with `Scrambler m m × UnitUpper m`
  let eW : Fin r' ≃ W := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hW.2.1])).symm
  let K₁ : Matrix (Fin r') (Fin m) (ZMod 2) := Matrix.of fun i l => (eW i).val 0 l.val
  let K₂ : Matrix (Fin r') (Fin m) (ZMod 2) := Matrix.of fun i l => (eW i).val 1 l.val
  let Wmat : Matrix (Fin r') (Fin m) (ZMod 2) := K₂ * antiDiag m
  let eLU : (Fin 2 → Scrambler m m) ≃ Scrambler m m × UnitUpper m :=
    { toFun := fun M => (M 0, unitLowerEquivUpper m (M 1))
      invFun := fun p => ![p.1, (unitLowerEquivUpper m).symm p.2]
      left_inv := fun M => by
        funext j
        fin_cases j <;> simp
      right_inv := fun ⟨L, U⟩ => by simp }
  have hsurv_iff : ∀ M : Fin 2 → Scrambler m m,
      AllSurviveAt G M W ↔ K₁ * (eLU M).1.val = Wmat * (eLU M).2.val := by
    intro M
    constructor
    · intro hS
      ext i c
      have h0 := congrFun (hS (eW i).val (eW i).property) c
      simp only [evalFreqAt, evalFreqAtLinear, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_two,
        Pi.add_apply, Matrix.vecMul, dotProduct, G, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.mul_one, Pi.zero_apply] at h0
      have heq := (zmod2_add_eq_zero_iff _ _).mp h0
      have hL : (K₁ * (eLU M).1.val) i c = ∑ l : Fin m, (eW i).val 0 l.val * (M 0).val l c := by
        simp [K₁, eLU, Matrix.mul_apply]
      have hR : (Wmat * (eLU M).2.val) i c =
          ∑ l : Fin m, (eW i).val 1 l.val * ((M 1).val * antiDiag m) l c := by
        have hmat : Wmat * (eLU M).2.val = K₂ * ((M 1).val * antiDiag m) := by
          simp only [Wmat, eLU, unitLowerEquivUpper, Equiv.coe_fn_mk]
          calc K₂ * antiDiag m * (antiDiag m * (M 1).val * antiDiag m)
              = K₂ * (antiDiag m * antiDiag m) * ((M 1).val * antiDiag m) := by
                  simp only [Matrix.mul_assoc]
            _ = K₂ * ((M 1).val * antiDiag m) := by rw [antiDiag_mul_self, Matrix.mul_one]
        rw [hmat]
        simp [K₂, Matrix.mul_apply]
      rw [hL, hR]
      exact heq
    · intro hmat k hk
      let i : Fin r' := eW.symm ⟨k, hk⟩
      have hik : (eW i).val = k := by simp [i]
      ext c
      have h1 := congrFun (congrFun hmat i) c
      have hL : (K₁ * (eLU M).1.val) i c = ∑ l : Fin m, k 0 l.val * (M 0).val l c := by
        simp [K₁, eLU, Matrix.mul_apply, hik]
      have hR : (Wmat * (eLU M).2.val) i c =
          ∑ l : Fin m, k 1 l.val * ((M 1).val * antiDiag m) l c := by
        have hm2 : Wmat * (eLU M).2.val = K₂ * ((M 1).val * antiDiag m) := by
          simp only [Wmat, eLU, unitLowerEquivUpper, Equiv.coe_fn_mk]
          calc K₂ * antiDiag m * (antiDiag m * (M 1).val * antiDiag m)
              = K₂ * (antiDiag m * antiDiag m) * ((M 1).val * antiDiag m) := by
                  simp only [Matrix.mul_assoc]
            _ = K₂ * ((M 1).val * antiDiag m) := by rw [antiDiag_mul_self, Matrix.mul_one]
        rw [hm2]
        simp [K₂, Matrix.mul_apply, hik]
      rw [hL, hR] at h1
      simp only [evalFreqAt, evalFreqAtLinear, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_two,
        Pi.add_apply, Matrix.vecMul, dotProduct, G, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.mul_one, Pi.zero_apply]
      exact (zmod2_add_eq_zero_iff _ _).mpr h1
  have hcard_filt :
      (Finset.univ.filter (fun M : Fin 2 → Scrambler m m => AllSurviveAt G M W)).card =
        Fintype.card { p : Scrambler m m × UnitUpper m // K₁ * p.1.val = Wmat * p.2.val } := by
    rw [← Fintype.card_subtype]
    apply Fintype.card_congr
    refine
      { toFun := fun ⟨M, hM⟩ => ⟨eLU M, (hsurv_iff M).mp hM⟩
        invFun := fun ⟨p, hp⟩ => ⟨eLU.symm p, (hsurv_iff (eLU.symm p)).mpr (by simpa using hp)⟩
        left_inv := fun ⟨M, _⟩ => Subtype.ext (eLU.symm_apply_apply M)
        right_inv := fun ⟨p, _⟩ => Subtype.ext (eLU.apply_symm_apply p) }
  have hcard_tot : Fintype.card (Fin 2 → Scrambler m m) = 2 ^ (m * (m - 1)) := by
    rw [Fintype.card_fun, Fintype.card_fin, sq]
    exact card_scrambler_sq_mul_self m
  rw [hcard_filt, hcard_tot]
  by_cases hne : Nonempty { p : Scrambler m m × UnitUpper m // K₁ * p.1.val = Wmat * p.2.val }
  swap
  · rw [Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hne), Nat.cast_zero, zero_div]
    exact two_zpow_nonneg _
  rcases hne with ⟨⟨⟨L₀, U₀⟩, hLU₀⟩⟩
  -- Existence of `(L₀, U₀)` + linear independence of `W` implies `RowInj Wmat`!
  have hWmat : RowInj Wmat := by
    intro z₁ z₂ hz
    let z : Fin r' → ZMod 2 := z₁ + z₂
    have hzW : z ᵥ* Wmat = 0 := by
      ext c
      have h1 : (z₁ ᵥ* Wmat) c = (z₂ ᵥ* Wmat) c := congrFun hz c
      simp only [z, Matrix.add_vecMul, Pi.add_apply, Pi.zero_apply]
      exact (zmod2_add_eq_zero_iff _ _).mpr h1
    have hzK₂ : z ᵥ* K₂ = 0 := by
      calc z ᵥ* K₂ = z ᵥ* (Wmat * antiDiag m) := by
              simp [Wmat, Matrix.mul_assoc, antiDiag_mul_self]
        _ = (z ᵥ* Wmat) ᵥ* antiDiag m := (Matrix.vecMul_vecMul _ _ _).symm
        _ = 0 := by rw [hzW, Matrix.zero_vecMul]
    have hzK₁L : (z ᵥ* K₁) ᵥ* L₀.val = 0 := by
      rw [Matrix.vecMul_vecMul, hLU₀, ← Matrix.vecMul_vecMul, hzW, Matrix.zero_vecMul]
    have hzK₁ : z ᵥ* K₁ = 0 := vecMul_eq_zero_of_unitLowerTri L₀ hzK₁L
    have hlin : ∑ i : Fin r', z i • (eW i : Freq 2) = 0 := by
      ext j l
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, FunLike.coe_sum,
        FunLike.coe_smul, Pi.zero_apply, zero_apply]
      by_cases hl : l < m
      · fin_cases j
        · simpa [K₁, Matrix.vecMul, dotProduct] using congrFun hzK₁ ⟨l, hl⟩
        · simpa [K₂, Matrix.vecMul, dotProduct] using congrFun hzK₂ ⟨l, hl⟩
      · apply Finset.sum_eq_zero
        intro i _
        rw [apply_eq_zero_of_finsetHeight_le hWh (eW i).property j (by omega), mul_zero]
    have hli_eW : LinearIndependent (ZMod 2) (fun i : Fin r' => (eW i : Freq 2)) :=
      hW.2.2.comp eW eW.injective
    have hz0 := Fintype.linearIndependent_iff.mp hli_eW z hlin
    ext i
    exact (zmod2_add_eq_zero_iff _ _).mp (hz0 i)
  have hr'_le : r' ≤ m := rowInj_le hWmat
  have hbound := card_lu_solutions_le m hm r' K₁ Wmat hWmat
  have hcast :
    (Fintype.card { p : Scrambler m m × UnitUpper m // K₁ * p.1.val = Wmat * p.2.val } : ℝ) ≤
      (2 : ℝ) ^ ((m - r') * (m - 1)) := by exact_mod_cast hbound
  have hden : (0 : ℝ) < ((2 ^ (m * (m - 1)) : ℕ) : ℝ) := by positivity
  calc (Fintype.card { p : Scrambler m m × UnitUpper m // K₁ * p.1.val = Wmat * p.2.val } : ℝ) /
        ((2 ^ (m * (m - 1)) : ℕ) : ℝ)
      ≤ (2 : ℝ) ^ ((m - r') * (m - 1)) / (2 : ℝ) ^ (m * (m - 1)) := by
        rw [Nat.cast_pow, Nat.cast_ofNat]
        exact div_le_div_of_nonneg_right hcast (by positivity)
    _ = (2 : ℝ) ^ (((((m - r') * (m - 1) : ℕ) : ℤ)) - ((m * (m - 1) : ℕ) : ℤ)) := by
        rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_natCast]
    _ = (2 : ℝ) ^ ((((min r' m : ℕ) : ℤ)) - ((m * r' : ℕ) : ℤ)) := by
        congr 1
        have hmin : min r' m = r' := min_eq_left hr'_le
        rw [hmin]
        have h1 : ((m - r' : ℕ) : ℤ) = (m : ℤ) - (r' : ℤ) := Int.ofNat_sub hr'_le
        have h2 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := Int.ofNat_sub hm
        push_cast [h1, h2]
        ring

/-! ### Section 4: Unified Refined Universal Lower Bound `L_new(s, m, r)` & `s = 2` Optimality -/

/-- The column-rank capacity `f_r(t) = ∑_{u=0}^{t-1} min(r, u)` bounding the image dimension of
the strictly lower-triangular scrambling map `N ↦ W * N` for `W ∈ 𝔽₂^{r × t}`. -/
def fCap (r t : ℕ) : ℕ :=
  ∑ u ∈ Finset.range t, min r u

lemma two_mul_fCap_of_le {r t : ℕ} (h : t ≤ r) : 2 * fCap r t = t * (t - 1) := by
  induction t with
  | zero => simp [fCap]
  | succ k ih =>
    have hk : k ≤ r := by omega
    rw [fCap, Finset.sum_range_succ, mul_add]
    have hmin : min r k = k := min_eq_right hk
    rw [hmin, ← fCap, ih hk]
    cases k with
    | zero => simp
    | succ n =>
      simp only [Nat.add_sub_cancel]
      ring

lemma two_mul_fCap_of_ge {r t : ℕ} (h : r ≤ t) : 2 * fCap r t + r * (r + 1) = 2 * r * t := by
  refine Nat.le_induction ?base ?step t h
  case base =>
    rw [two_mul_fCap_of_le le_rfl]
    cases r with
    | zero => simp
    | succ n =>
      simp only [Nat.add_sub_cancel]
      ring
  case step =>
    intro k hk ih
    rw [fCap, Finset.sum_range_succ, mul_add, min_eq_left hk, ← fCap]
    linarith

/-- Strictly lower-triangular `t × t` binary matrices parameterized column-by-column. -/
abbrev SLTBlock (t : ℕ) := (c : Fin t) → { a : Fin t // c.val < a.val } → ZMod 2

lemma card_gt_fin (t : ℕ) (c : Fin t) :
    Fintype.card { a : Fin t // c.val < a.val } = t - 1 - c.val := by
  rw [← Fintype.card_fin (t - 1 - c.val)]
  apply Fintype.card_congr
  refine
    { toFun := fun a => ⟨a.val.val - c.val - 1, by omega⟩
      invFun := fun u => ⟨⟨c.val + 1 + u.val, by omega⟩, by dsimp; omega⟩
      left_inv := fun ⟨a, ha⟩ => Subtype.ext (Fin.ext (by dsimp; omega))
      right_inv := fun u => Fin.ext (by dsimp; omega) }

/-- Splitting a square `m × m` unit lower-triangular scrambler into its top-left `t × t`
strictly lower-triangular block `SLTBlock t` and the remaining free entries in rows `≥ t`. -/
def scramblerEquivSLTBlock {m t : ℕ} (ht : t ≤ m) :
    Scrambler m m ≃ SLTBlock t × ({ p : FreePos m m // t ≤ p.val.1.val } → ZMod 2) where
  toFun M :=
    (fun c a => M.val ⟨a.val.val, lt_of_lt_of_le a.val.isLt ht⟩ ⟨c.val, lt_of_lt_of_le c.isLt ht⟩,
     fun q => M.val q.val.val.1 q.val.val.2)
  invFun p :=
    (scramblerEquivFree m m).symm fun pos =>
      if h : pos.val.1.val < t then
        p.1 ⟨pos.val.2.val, by omega⟩ ⟨⟨pos.val.1.val, h⟩, pos.property⟩
      else
        p.2 ⟨pos, by omega⟩
  left_inv M := by
    apply (scramblerEquivFree m m).injective
    rw [Equiv.apply_symm_apply]
    funext ⟨⟨i, c⟩, hic⟩
    simp only [scramblerEquivFree, Equiv.coe_fn_mk]
    split_ifs with hi <;> rfl
  right_inv p := by
    rcases p with ⟨N, R⟩
    apply Prod.ext
    · funext c ⟨a, hca⟩
      simp only [scramblerEquivFree, Equiv.coe_fn_symm_mk, Matrix.of_apply, dite_eq_left hca,
        dite_eq_left a.isLt]
    · funext ⟨⟨⟨i, c⟩, hic⟩, hi⟩
      have hnot : ¬ i.val < t := by dsimp at hi; omega
      simp only [scramblerEquivFree, Equiv.coe_fn_symm_mk, Matrix.of_apply, dite_eq_left hic,
        dite_eq_right hnot]

/-- Unified refined universal lower bound (`L_new(s, m, r)`):
For EVERY `s, m, r : ℕ`, EVERY truncation vector `t : Fin s → ℕ` with `t j ≤ m` and
`∑ j, t j = m + r`, and EVERY tuple of generating matrices `G : Fin s → Matrix (Fin m) (Fin m)
(ZMod 2)`
(singular or nonsingular):
  `R_{m,r}(G) ≥ m * r - ∑ j, fCap r (t j)`. -/
theorem rankDeficiency_ge_refined {s m r : ℕ}
    (t : Fin s → ℕ) (ht : ∀ j, t j ≤ m) (hsum : ∑ j : Fin s, t j = m + r)
    (G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) :
    (m * r : ℝ) - ∑ j : Fin s, (fCap r (t j) : ℝ) ≤ rankDeficiency G r := by
  -- Step 1: Extract `r` linearly independent vectors in the left kernel of the stacked top-`t j`
  -- rows
  let DomW := ∀ j : Fin s, Fin (t j) → ZMod 2
  let Φ : DomW →ₗ[ZMod 2] (Fin m → ZMod 2) :=
    { toFun := fun x col =>
        ∑ j : Fin s, ∑ a : Fin (t j), x j a * G j ⟨a.val, lt_of_lt_of_le a.isLt (ht j)⟩ col
      map_add' := fun x y => by
        ext col
        change (∑ j : Fin s, ∑ a : Fin (t j),
          (x j a + y j a) * G j ⟨a.val, lt_of_lt_of_le a.isLt (ht j)⟩ col) =
          (∑ j : Fin s, ∑ a : Fin (t j), x j a * G j ⟨a.val, lt_of_lt_of_le a.isLt (ht j)⟩ col) +
          (∑ j : Fin s, ∑ a : Fin (t j), y j a * G j ⟨a.val, lt_of_lt_of_le a.isLt (ht j)⟩ col)
        simp only [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        ext col
        change (∑ j : Fin s, ∑ a : Fin (t j),
          (c * x j a) * G j ⟨a.val, lt_of_lt_of_le a.isLt (ht j)⟩ col) =
          c * ∑ j : Fin s, ∑ a : Fin (t j), x j a * G j ⟨a.val, lt_of_lt_of_le a.isLt (ht j)⟩ col
        simp only [mul_assoc, Finset.mul_sum] }
  have hfin_dom : Module.finrank (ZMod 2) DomW = m + r := by
    dsimp only [DomW]
    rw [Module.finrank_pi_fintype]
    refine (Finset.sum_congr rfl fun j _ => ?_).trans hsum
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hker_ge : r ≤ Module.finrank (ZMod 2) (LinearMap.ker Φ) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker Φ
    have hrg : Module.finrank (ZMod 2) (LinearMap.range Φ) ≤ m := by
      have := Submodule.finrank_le (LinearMap.range Φ)
      rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
    omega
  let bker := Module.finBasis (ZMod 2) (LinearMap.ker Φ)
  let w : Fin r → DomW := fun i => (bker ⟨i.val, lt_of_lt_of_le i.isLt hker_ge⟩).val
  have hw_ker : ∀ i : Fin r, Φ (w i) = 0 := fun i =>
    LinearMap.mem_ker.mp (bker ⟨i.val, lt_of_lt_of_le i.isLt hker_ge⟩).property
  have hw_li : LinearIndependent (ZMod 2) w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    let c' : Fin (Module.finrank (ZMod 2) (LinearMap.ker Φ)) → ZMod 2 := fun idx =>
      if h : idx.val < r then c ⟨idx.val, h⟩ else 0
    have hsum' : ∑ idx, c' idx • bker idx = 0 := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul, ZeroMemClass.coe_zero]
      rw [← Finset.sum_subset
            (s₁ := Finset.univ.image (fun a : Fin r =>
              (⟨a.val, lt_of_lt_of_le a.isLt hker_ge⟩ :
                Fin (Module.finrank (ZMod 2) (LinearMap.ker Φ)))))
            (Finset.subset_univ _)]
      · rw [Finset.sum_image (by
            intro a _ b _ hab
            dsimp only at hab
            exact Fin.ext (congrArg (Fin.val : Fin (Module.finrank (ZMod 2) (LinearMap.ker Φ)) →
              ℕ) hab))]
        have heq :
            ∑ a : Fin r, c' ⟨a.val, lt_of_lt_of_le a.isLt hker_ge⟩ •
              (bker ⟨a.val, lt_of_lt_of_le a.isLt hker_ge⟩).val =
            ∑ a : Fin r, c a • w a := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [c', w, a.isLt, ↓reduceDIte]
        rw [heq, hc]
      · intro idx _ hnot
        have hge : ¬ idx.val < r := by
          intro hlt
          apply hnot
          exact Finset.mem_image.mpr ⟨⟨idx.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
        simp [c', hge]
    have h0 := Fintype.linearIndependent_iff.mp bker.linearIndependent c' hsum'
      ⟨i.val, lt_of_lt_of_le i.isLt hker_ge⟩
    simpa [c', i.isLt] using h0
  -- Embed `DomW` injectively into `Freq s`
  let embedDom : DomW →ₗ[ZMod 2] Freq s :=
    { toFun := fun x j => ∑ a : Fin (t j), Finsupp.single a.val (x j a)
      map_add' := fun x y => by
        ext j l
        change (∑ a : Fin (t j), Finsupp.single a.val (x j a + y j a)) l =
          (∑ a : Fin (t j), Finsupp.single a.val (x j a)) l +
          (∑ a : Fin (t j), Finsupp.single a.val (y j a)) l
        simp only [Finsupp.single_add, Finset.sum_add_distrib, add_apply]
      map_smul' := fun c x => by
        ext j l
        change (∑ a : Fin (t j), Finsupp.single a.val (c * x j a)) l =
          c * (∑ a : Fin (t j), Finsupp.single a.val (x j a)) l
        simp only [FunLike.coe_sum, Finset.sum_apply, Finsupp.single_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs <;> simp }
  have hembed_apply : ∀ (x : DomW) (j : Fin s) (l : ℕ),
      embedDom x j l = if hl : l < t j then x j ⟨l, hl⟩ else 0 := by
    intro x j l
    simp only [embedDom, LinearMap.coe_mk, AddHom.coe_mk, FunLike.coe_sum,
      Finset.sum_apply, Finsupp.single_apply]
    split_ifs with hl
    · rw [Finset.sum_eq_single ⟨l, hl⟩]
      · simp
      · intro a _ ha
        have hne : l ≠ a.val := fun h => ha (Fin.ext h.symm)
        rw [ite_eq_right hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · apply Finset.sum_eq_zero
      intro a _
      have hne : l ≠ a.val := by omega
      rw [ite_eq_right hne]
  have hembed_inj : Function.Injective embedDom := by
    intro x y hxy
    funext j a
    have h1 : embedDom x j a.val = embedDom y j a.val := by rw [hxy]
    simpa [hembed_apply, a.isLt] using h1
  let k : Fin r → Freq s := fun i => embedDom (w i)
  have hk_li : LinearIndependent (ZMod 2) k := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h1 : embedDom (∑ i : Fin r, c i • w i) = embedDom 0 := by
      rw [map_sum, map_zero]
      simpa [k] using hc
    exact Fintype.linearIndependent_iff.mp hw_li c (hembed_inj h1)
  have hk_inj : Function.Injective k := hk_li.injective
  let V : Finset (Freq s) := Finset.univ.image k
  have hV_valid : IsValidFreqSet r V := by
    refine ⟨?_, ?_, ?_⟩
    · intro u hu
      rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
      exact hk_li.ne_zero i
    · rw [Finset.card_image_of_injective _ hk_inj, Finset.card_fin]
    · let eV : Fin r ≃ V :=
        Equiv.ofBijective
          (fun i : Fin r => (⟨k i, Finset.mem_image_of_mem k (Finset.mem_univ i)⟩ : V))
          ⟨fun a b h => hk_inj (congrArg (Subtype.val : V → Freq s) h),
           fun ⟨u, hu⟩ => by
             rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
             exact ⟨i, rfl⟩⟩
      have heq : (fun u : V => (u : Freq s)) = k ∘ eV.symm := by
        funext ⟨u, hu⟩
        rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
        change k i = k (eV.symm (eV i))
        rw [eV.symm_apply_apply]
      rw [heq]
      exact hk_li.comp eV.symm eV.symm.injective
  have hV_height : finsetHeight V ≤ m := by
    apply Finset.sup_le
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
    apply Finset.sup_le
    intro j _
    apply Finset.sup_le
    intro l hl
    rw [Finsupp.mem_support_iff] at hl
    rw [hembed_apply] at hl
    split_ifs at hl with hlt
    · have := ht j; omega
    · exact absurd rfl hl
  -- Step 2: Factor the survival condition `AllSurviveAt G M V` through column-wise maps `colMap j
  -- c`
  let colMap : ∀ (j : Fin s) (c : Fin (t j)),
      ({ a : Fin (t j) // c.val < a.val } → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2) :=
    fun j c =>
      { toFun := fun v i => ∑ a : { a : Fin (t j) // c.val < a.val }, w i j a.val * v a
        map_add' := fun v₁ v₂ => by
          ext i; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun d v => by
          ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring }
  let DomN := ∀ j : Fin s, SLTBlock (t j)
  let Mid := ∀ j : Fin s, ∀ c : Fin (t j), LinearMap.range (colMap j c)
  let A' : DomN →ₗ[ZMod 2] Mid :=
    { toFun := fun N j c => ⟨colMap j c (N j c), ⟨N j c, rfl⟩⟩
      map_add' := fun N₁ N₂ => by
        funext j c
        apply Subtype.ext
        exact map_add (colMap j c) (N₁ j c) (N₂ j c)
      map_smul' := fun d N => by
        funext j c
        apply Subtype.ext
        exact map_smul (colMap j c) d (N j c) }
  let B_inc : Mid →ₗ[ZMod 2] (Fin r → Fin m → ZMod 2) :=
    { toFun := fun Y i col =>
        ∑ j : Fin s, ∑ c : Fin (t j), (Y j c).val i * G j ⟨c.val, lt_of_lt_of_le c.isLt (ht j)⟩ col
      map_add' := fun Y₁ Y₂ => by
        ext i col
        change (∑ j : Fin s, ∑ c : Fin (t j),
          ((Y₁ j c).val i + (Y₂ j c).val i) * G j ⟨c.val, lt_of_lt_of_le c.isLt (ht j)⟩ col) =
          (∑ j : Fin s, ∑ c : Fin (t j),
            (Y₁ j c).val i * G j ⟨c.val, lt_of_lt_of_le c.isLt (ht j)⟩ col) +
          (∑ j : Fin s, ∑ c : Fin (t j),
            (Y₂ j c).val i * G j ⟨c.val, lt_of_lt_of_le c.isLt (ht j)⟩ col)
        simp only [add_mul, Finset.sum_add_distrib]
      map_smul' := fun d Y => by
        ext i col
        change (∑ j : Fin s, ∑ c : Fin (t j),
          (d * (Y j c).val i) * G j ⟨c.val, lt_of_lt_of_le c.isLt (ht j)⟩ col) =
          d * ∑ j : Fin s, ∑ c : Fin (t j),
            (Y j c).val i * G j ⟨c.val, lt_of_lt_of_le c.isLt (ht j)⟩ col
        simp only [mul_assoc, Finset.mul_sum] }
  let Ψ : DomN →ₗ[ZMod 2] (Fin r → Fin m → ZMod 2) := B_inc.comp A'
  -- Step 3: Show `evalFreqAt G M (k i) col = Ψ (proj M) i col`
  let proj : (Fin s → Scrambler m m) → DomN :=
    fun M j => (scramblerEquivSLTBlock (ht j) (M j)).1
  have heval_eq : ∀ (M : Fin s → Scrambler m m) (i : Fin r) (col : Fin m),
      evalFreqAt G M (k i) col = Ψ (proj M) i col := by
    intro M i col
    have hphi0 : Φ (w i) col = 0 := congrFun (hw_ker i) col
    have hlhs :
        evalFreqAt G M (k i) col =
          Φ (w i) col +
            ∑ j : Fin s, ∑ a : Fin (t j), w i j a *
              ∑ c : Fin (t j),
                (if h : c.val <
                  a.val then proj M j c ⟨a, h⟩ * G j ⟨c.val, lt_of_lt_of_le c.isLt (ht j)⟩ col
                 else 0) := by
      simp only [evalFreqAt, evalFreqAtLinear, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
        Matrix.vecMul, dotProduct, Φ]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      -- Restrict the `Fin m` sum over `a` to `Fin (t j)`
      have ha_split :
          ∑ a : Fin m, k i j a.val * ((M j).val * G j) a col =
            ∑ a : Fin (t j),
              w i j a * ((M j).val * G j) ⟨a.val, lt_of_lt_of_le a.isLt (ht j)⟩ col :=
              by
        rw [← Finset.sum_subset (s₁ :=
          Finset.univ.image (Fin.castLE (ht j))) (Finset.subset_univ _)]
        · rw [Finset.sum_image (by intro x _ y _ hxy; exact Fin.castLE_injective (ht j) hxy)]
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [k, hembed_apply, Fin.val_castLE, a.isLt, ↓reduceDIte]
          rfl
        · intro a _ ha
          have hge : ¬ a.val < t j := by
            intro hlt
            apply ha
            exact Finset.mem_image.mpr ⟨⟨a.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
          simp [k, hembed_apply, hge]
      rw [ha_split, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← mul_add]
      congr 1
      -- Expand `((M j).1 * G j) ⟨a.val, _⟩ col` using unit lower-triangularity of `M j`
      simp only [Matrix.mul_apply]
      rw [← Finset.sum_subset (s₁ := Finset.univ.image (Fin.castLE (ht j))) (Finset.subset_univ _)]
      · rw [Finset.sum_image (by intro x _ y _ hxy; exact Fin.castLE_injective (ht j) hxy)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
        have hdiag : (M j).val ⟨a.val, lt_of_lt_of_le a.isLt (ht j)⟩ (Fin.castLE (ht j) a) = 1 :=
          (M j).property.1 _ _ rfl
        rw [hdiag, one_mul]
        congr 1
        rw [← Finset.add_sum_erase Finset.univ (fun c : Fin (t j) =>
            if h : c.val <
              a.val then proj M j c ⟨a, h⟩ * G j ⟨c.val, lt_of_lt_of_le c.isLt (ht j)⟩ col
            else 0) (Finset.mem_univ a)]
        simp only [lt_self_iff_false, ↓reduceDIte, zero_add]
        refine Finset.sum_congr rfl fun c hc => ?_
        have hne : c ≠ a := (Finset.mem_erase.mp hc).1
        by_cases hca : c.val < a.val
        · rw [dite_eq_left hca]
          rfl
        · rw [dite_eq_right hca]
          have hlt : a.val < c.val := by
            have hval_ne : c.val ≠ a.val := fun h => hne (Fin.ext h)
            omega
          rw [(M j).property.2 ⟨a.val, lt_of_lt_of_le a.isLt (ht j)⟩ (Fin.castLE (ht j) c) hlt,
            zero_mul]
      · intro b _ hb
        have hge : t j ≤ b.val := by
          by_contra hlt
          push Not at hlt
          apply hb
          exact Finset.mem_image.mpr ⟨⟨b.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
        have hab : a.val < b.val := lt_of_lt_of_le a.isLt hge
        rw [(M j).property.2 ⟨a.val, lt_of_lt_of_le a.isLt (ht j)⟩ b hab, zero_mul]
    rw [hlhs, hphi0, zero_add]
    -- Swap sums over `a` and `c` to match `Ψ (proj M) i col`
    simp only [Ψ, LinearMap.comp_apply, B_inc, A', colMap, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun a : Fin (t j) => c.val < a.val)
          (Finset.subset_univ _)]
    · refine Finset.sum_bij (fun a ha =>
        (⟨a, (Finset.mem_filter.mp ha).2⟩ : { a : Fin (t j) // c.val < a.val }))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun a _ => ⟨a.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.property⟩, Subtype.ext rfl⟩)
        (fun a ha => by
          have hca : c.val < a.val := (Finset.mem_filter.mp ha).2
          rw [dite_eq_left hca, mul_assoc])
    · intro a _ ha
      have hnot : ¬ c.val < a.val := by
        intro hca
        exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hca⟩)
      rw [dite_eq_right hnot, mul_zero]
  have hsurv_iff : ∀ M : Fin s → Scrambler m m, AllSurviveAt G M V ↔ proj M ∈ LinearMap.ker Ψ := by
    intro M
    rw [LinearMap.mem_ker]
    constructor
    · intro hS
      ext i col
      rw [← heval_eq M i col]
      exact congrFun (hS (k i) (Finset.mem_image_of_mem k (Finset.mem_univ i))) col
    · intro hker u hu
      rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
      ext col
      rw [heval_eq M i col, hker]
      rfl
  -- Step 4: Exact survival probability `ℙ(V) = 2^{-finrank (range Ψ)}`
  let : Fintype (LinearMap.ker Ψ) := Fintype.ofFinite _
  have hprob_eq :
      survivalProb G V = (2 : ℝ) ^ (-(Module.finrank (ZMod 2) (LinearMap.range Ψ) : ℤ)) := by
    rw [← survivalProbAt_eq_survivalProb G V le_rfl hV_height]
    unfold survivalProbAt
    let Rest := ∀ j : Fin s, { p : FreePos m m // t j ≤ p.val.1.val } → ZMod 2
    let e : (Fin s → Scrambler m m) ≃ DomN × Rest :=
      (Equiv.piCongrRight fun j => scramblerEquivSLTBlock (ht j)).trans
        (Equiv.arrowProdEquivProdArrow _ _ _)
    have htot : Fintype.card (Fin s → Scrambler m m) = Fintype.card DomN * Fintype.card Rest := by
      rw [Fintype.card_congr e, Fintype.card_prod]
    have hfilt :
        (Finset.univ.filter (fun M : Fin s → Scrambler m m => AllSurviveAt G M V)).card =
          Fintype.card (LinearMap.ker Ψ) * Fintype.card Rest := by
      rw [← Fintype.card_subtype, ← Fintype.card_prod]
      apply Fintype.card_congr
      refine
        { toFun := fun ⟨M, hM⟩ => (⟨(e M).1, (hsurv_iff M).mp hM⟩, (e M).2)
          invFun := fun ⟨⟨N, hN⟩, R⟩ =>
            ⟨e.symm (N, R), (hsurv_iff (e.symm (N, R))).mpr (by
              have hfst : proj (e.symm (N, R)) = N := congrArg Prod.fst (e.apply_symm_apply (N, R))
              rwa [hfst])⟩
          left_inv := fun ⟨M, _⟩ => Subtype.ext (e.symm_apply_apply M)
          right_inv := fun ⟨⟨N, _⟩, R⟩ => by
            dsimp only
            rw [Prod.mk.injEq]
            exact ⟨Subtype.ext (congrArg Prod.fst (e.apply_symm_apply (N, R))),
                   congrArg Prod.snd (e.apply_symm_apply (N, R))⟩ }
    have hRpos : (0 : ℝ) < (Fintype.card Rest : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    rw [hfilt, htot, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ (ne_of_gt hRpos)]
    rw [card_eq_two_pow_finrank (LinearMap.ker Ψ), card_eq_two_pow_finrank DomN,
        Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    have hrk := LinearMap.finrank_range_add_finrank_ker Ψ
    have hdom_eq : Module.finrank (ZMod 2) DomN =
        Module.finrank (ZMod 2) (LinearMap.range Ψ) + Module.finrank (ZMod 2) (LinearMap.ker Ψ) :=
      hrk.symm
    rw [hdom_eq, pow_add, zpow_neg, zpow_natCast]
    have hker_pos : (2 : ℝ) ^ Module.finrank (ZMod 2) (LinearMap.ker Ψ) ≠ 0 := by positivity
    rw [mul_comm ((2 : ℝ) ^ Module.finrank (ZMod 2) (LinearMap.range Ψ)),
        div_mul_eq_div_div, div_self hker_pos, one_div]
  -- Step 5: Bound `finrank (range Ψ) ≤ ∑ j, fCap r (t j)`
  have hrank_le : Module.finrank (ZMod 2) (LinearMap.range Ψ) ≤ ∑ j : Fin s, fCap r (t j) := by
    have h1 : Module.finrank (ZMod 2) (LinearMap.range Ψ) ≤
        Module.finrank (ZMod 2) (LinearMap.range B_inc) :=
      Submodule.finrank_mono (LinearMap.range_comp_le_range A' B_inc)
    have h2 : Module.finrank (ZMod 2) (LinearMap.range B_inc) ≤ Module.finrank (ZMod 2) Mid :=
      LinearMap.finrank_range_le B_inc
    have h3 : Module.finrank (ZMod 2) Mid =
        ∑ j : Fin s, ∑ c : Fin (t j), Module.finrank (ZMod 2) (LinearMap.range (colMap j c)) := by
      dsimp only [Mid]
      rw [Module.finrank_pi_fintype]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Module.finrank_pi_fintype]
    have h4 : ∀ (j : Fin s) (c : Fin (t j)),
        Module.finrank (ZMod 2) (LinearMap.range (colMap j c)) ≤ min r (t j - 1 - c.val) := by
      intro j c
      apply le_min
      · have := Submodule.finrank_le (LinearMap.range (colMap j c))
        rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
      · have := LinearMap.finrank_range_le (colMap j c)
        rwa [Module.finrank_fintype_fun_eq_card, card_gt_fin] at this
    have h5 : ∀ j : Fin s, (∑ c : Fin (t j), min r (t j - 1 - c.val)) = fCap r (t j) := by
      intro j
      have hrev : (∑ c : Fin (t j), min r (t j - 1 - c.val)) = ∑ c : Fin (t j), min r c.val := by
        refine (Finset.sum_congr rfl fun c _ => ?_).trans
          (Equiv.sum_comp Fin.revPerm (fun c : Fin (t j) => min r c.val))
        simp only [Fin.revPerm_apply, Fin.val_rev]
        congr 1
        omega
      rw [hrev, Fin.sum_univ_eq_sum_range (fun u => min r u) (t j)]
      rfl
    calc Module.finrank (ZMod 2) (LinearMap.range Ψ)
        ≤ Module.finrank (ZMod 2) Mid := le_trans h1 h2
      _ = ∑ j : Fin s, ∑ c : Fin (t j), Module.finrank (ZMod 2) (LinearMap.range (colMap j c)) := h3
      _ ≤ ∑ j : Fin s, ∑ c : Fin (t j), min r (t j - 1 - c.val) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun c _ => h4 j c
      _ = ∑ j : Fin s, fCap r (t j) := Finset.sum_congr rfl fun j _ => h5 j
  -- Step 6: Conclude `m * r - ∑ j, fCap r (t j) ≤ rankDeficiency G r`
  have hprob_ge : (2 : ℝ) ^ (-(∑ j : Fin s, fCap r (t j) : ℤ)) ≤ survivalProb G V := by
    rw [hprob_eq]
    apply zpow_le_zpow_right₀ (by norm_num)
    have : (Module.finrank (ZMod 2) (LinearMap.range Ψ) : ℤ) ≤
      ((∑ j : Fin s, fCap r (t j) : ℕ) : ℤ) :=
      Int.ofNat_le.mpr hrank_le
    linarith
  have hmain := le_rankDeficiency_of_valid G hV_valid (two_zpow_pos _) hprob_ge
  rw [log2_two_zpow] at hmain
  push_cast at hmain
  linarith

/-- Quadratic universal lower bound in the small/linear-`r` regime (`(s - 1) * r ≤ m`):
For EVERY `s ≥ 2`, `m`, `r ≥ 1` with `(s - 1) * r ≤ m`, and EVERY tuple `G` (singular or not),
  `R_{m,r}(G) ≥ ((s - 2) * r² + s * r) / 2`. -/
theorem rankDeficiency_ge_quadratic {s m r : ℕ} (hs : 2 ≤ s) (hr : 1 ≤ r)
    (hmr : (s - 1) * r ≤ m) (G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) :
    (((s - 2) * r ^ 2 + s * r : ℕ) : ℝ) / 2 ≤ rankDeficiency G r := by
  let j₀ : Fin s := ⟨0, by omega⟩
  let t : Fin s → ℕ := fun j => if j = j₀ then m - (s - 2) * r else r
  have ht : ∀ j : Fin s, t j ≤ m := by
    intro j
    dsimp only [t]
    split_ifs
    · omega
    · have : 1 * r ≤ (s - 1) * r := Nat.mul_le_mul_right r (by omega)
      omega
  have hsum : ∑ j : Fin s, t j = m + r := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    have h0 : t j₀ = m - (s - 2) * r := by simp [t]
    have hrest : ∑ j ∈ Finset.univ.erase j₀, t j = (s - 1) * r := by
      have hconst : ∑ j ∈ Finset.univ.erase j₀, t j = ∑ _j ∈ Finset.univ.erase j₀, r :=
        Finset.sum_congr rfl fun j hj => by simp [t, (Finset.mem_erase.mp hj).1]
      rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j₀),
        Finset.card_fin, smul_eq_mul]
    rw [h0, hrest]
    have hle : (s - 2) * r ≤ m := le_trans (Nat.mul_le_mul_right r (by omega)) hmr
    have hsplit : (s - 1) * r = (s - 2) * r + r := by
      have : s - 1 = (s - 2) + 1 := by omega
      rw [this, add_mul, one_mul]
    omega
  have href := rankDeficiency_ge_refined t ht hsum G
  -- Compute `2 * ∑ j, fCap r (t j)` in exact `ℕ` arithmetic
  have hfsum : 2 * ∑ j : Fin s, fCap r (t j) + ((s - 2) * r ^ 2 + s * r) = 2 * (m * r) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), mul_add]
    have ht0_ge : r ≤ t j₀ := by
      simp only [t, ↓reduceIte]
      have hsplit : (s - 1) * r = (s - 2) * r + r := by
        have : s - 1 = (s - 2) + 1 := by omega
        rw [this, add_mul, one_mul]
      omega
    have hf0 := two_mul_fCap_of_ge ht0_ge
    have hrest : 2 * ∑ j ∈ Finset.univ.erase j₀, fCap r (t j) = (s - 1) * (r * (r - 1)) := by
      have hconst : ∑ j ∈ Finset.univ.erase j₀, fCap r (t j) =
          ∑ _j ∈ Finset.univ.erase j₀, fCap r r :=
        Finset.sum_congr rfl fun j hj => by simp [t, (Finset.mem_erase.mp hj).1]
      rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j₀),
        Finset.card_fin, smul_eq_mul, mul_left_comm, two_mul_fCap_of_le le_rfl]
    rw [hrest]
    have ht0_eq : t j₀ = m - (s - 2) * r := by simp [t]
    rw [ht0_eq] at hf0 ⊢
    zify [Nat.le_trans (Nat.mul_le_mul_right r (by omega : s - 2 ≤ s - 1)) hmr,
          (by omega : 2 ≤ s), (by omega : 1 ≤ s), hr] at hf0 ⊢
    have hf0' : (2 : ℤ) * (fCap r (m - (s - 2) * r) : ℤ) =
        2 * (r : ℤ) * ((m : ℤ) - ((s : ℤ) - 2) * (r : ℤ)) - (r : ℤ) * ((r : ℤ) + 1) := by
      linarith only [hf0]
    rw [hf0']
    ring
  have hfsum_real : 2 * (∑ j : Fin s, (fCap r (t j) : ℝ)) + (((s - 2) * r ^ 2 + s * r : ℕ) : ℝ) =
      2 * (m * r : ℝ) := by
    have hcast : ((2 * ∑ j : Fin s, fCap r (t j) + ((s - 2) * r ^ 2 + s * r) : ℕ) : ℝ) =
        ((2 * (m * r) : ℕ) : ℝ) := by exact_mod_cast hfsum
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_mul] at hcast
    simpa using hcast
  linarith

/-- Full-`r` universal lower bound at `r = (s - 1) * m`:
For EVERY `s ≥ 2`, `m ≥ 1`, and EVERY tuple `G` (singular or not),
  `R_{m,(s-1)m}(G) ≥ ((s - 2) * m² + s * m) / 2`. -/
theorem rankDeficiency_ge_full_m {s m : ℕ} (hs : 2 ≤ s) (hm : 1 ≤ m)
    (G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) :
    (((s - 2) * m ^ 2 + s * m : ℕ) : ℝ) / 2 ≤ rankDeficiency G ((s - 1) * m) := by
  let t : Fin s → ℕ := fun _ => m
  have hsum : ∑ j : Fin s, t j = m + (s - 1) * m := by
    simp only [t, Finset.sum_const, Finset.card_fin, smul_eq_mul]
    have : s = 1 + (s - 1) := by omega
    conv_lhs => rw [this, add_mul, one_mul]
  have href := rankDeficiency_ge_refined t (fun _ => le_rfl) hsum G
  have hmr : m ≤ (s - 1) * m := Nat.le_mul_of_pos_left m (by omega)
  have hfsum : 2 * ∑ j : Fin s, fCap ((s - 1) * m) (t j) + ((s - 2) * m ^ 2 + s * m) =
      2 * (m * ((s - 1) * m)) := by
    simp only [t, Finset.sum_const, Finset.card_fin, smul_eq_mul]
    rw [mul_left_comm, two_mul_fCap_of_le hmr]
    zify [(by omega : 2 ≤ s), (by omega : 1 ≤ s), hm]
    ring
  have hfsum_real :
      2 * (∑ j : Fin s, (fCap ((s - 1) * m) (t j) : ℝ)) + (((s - 2) * m ^ 2 + s * m : ℕ) : ℝ) =
        2 * ((m : ℝ) * (((s - 1) * m : ℕ) : ℝ)) := by
    have hcast : ((2 * ∑ j : Fin s, fCap ((s - 1) * m) (t j) + ((s - 2) * m ^ 2 + s * m) : ℕ) : ℝ) =
        ((2 * (m * ((s - 1) * m)) : ℕ) : ℝ) := by exact_mod_cast hfsum
    push_cast at hcast ⊢
    exact hcast
  linarith


end SolveAll.LinearScramblingRankDeficiency

end

end Papers.scrambling_rank
