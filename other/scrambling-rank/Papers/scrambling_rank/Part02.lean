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

public import Papers.scrambling_rank.Part01

/-!
# A Sharp Dimension Dichotomy for Rank-Deficiency Bounds under Random Linear Scrambling (Part 2)

Part 2 of 4 of the Lean 4 formalization of Hexagon `2612.01050v1`.
-/

namespace Papers.scrambling_rank

@[expose] public section

namespace SolveAll.LinearScramblingRankDeficiency
open scoped BigOperators Matrix

/-- Monotonicity of rank deficiency in `r`: `R_{m,r} ≤ R_{m,r+1}` for ALL `s ≥ 1` and ALL
generating matrices `G` (singular or nonsingular). -/
theorem rankDeficiency_le_succ {s m r : ℕ} (hs : 1 ≤ s)
    (G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) :
    rankDeficiency G r ≤ rankDeficiency G (r + 1) := by
  let S : Set ℝ := { x : ℝ | ∃ V : Finset (Freq s),
      IsValidFreqSet r V ∧ 0 < survivalProb G V ∧ x = log2 (survivalProb G V) }
  have hne : S.Nonempty := by
    rcases exists_valid_pos_survivalProb (r := r) hs G with ⟨V, hV, hpos⟩
    exact ⟨log2 (survivalProb G V), V, hV, hpos, rfl⟩
  unfold rankDeficiency
  suffices hsup : sSup S ≤ (m : ℝ) +
      sSup { x : ℝ | ∃ V : Finset (Freq s),
        IsValidFreqSet (r + 1) V ∧ 0 < survivalProb G V ∧ x = log2 (survivalProb G V) } by
    dsimp only [S] at hsup
    push_cast
    linarith
  apply csSup_le hne
  rintro x ⟨V, hV, hpos, rfl⟩
  let L := max m (finsetHeight V)
  have hmL : m ≤ L := le_max_left m _
  have hVL : finsetHeight V ≤ L := le_max_right m _
  let j₀ : Fin s := ⟨0, hs⟩
  let k_star : Freq s := Pi.single j₀ (Finsupp.single L 1)
  have hk_star_val : k_star j₀ L = 1 := by simp [k_star]
  have hk_star_ne_zero : k_star ≠ 0 := by
    intro h0
    have : k_star j₀ L = 0 := by rw [h0]; rfl
    rw [hk_star_val] at this
    exact one_ne_zero this
  have hk_star_not_mem : k_star ∉ V := by
    intro hmem
    have h0 := apply_eq_zero_of_finsetHeight_le hVL hmem j₀ le_rfl
    rw [hk_star_val] at h0
    exact one_ne_zero h0
  let V' : Finset (Freq s) := insert k_star V
  have hV'_valid : IsValidFreqSet (r + 1) V' := by
    refine ⟨?_, ?_, ?_⟩
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hkV
      · exact hk_star_ne_zero
      · exact hV.1 k hkV
    · rw [Finset.card_insert_of_notMem hk_star_not_mem, hV.2.1]
    · rw [Fintype.linearIndependent_iff]
      intro c hc
      have hc_star : c ⟨k_star, Finset.mem_insert_self k_star V⟩ = 0 := by
        have heval : (∑ y : V', c y • (y : Freq s)) j₀ L = 0 := by rw [hc]; rfl
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, FunLike.coe_sum,
          FunLike.coe_smul] at heval
        rw [Finset.sum_eq_single (⟨k_star, Finset.mem_insert_self k_star V⟩ : V')] at heval
        · simpa [hk_star_val] using heval
        · intro y _ hy
          have hyV : (y : Freq s) ∈ V := by
            rcases Finset.mem_insert.mp y.property with heq | hmem
            · exact absurd (Subtype.ext heq) hy
            · exact hmem
          rw [apply_eq_zero_of_finsetHeight_le hVL hyV j₀ le_rfl, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hc_V : ∀ y : V, c ⟨y.val, Finset.mem_insert_of_mem y.property⟩ = 0 := by
        have hsumV : ∑ y : V, c ⟨y.val, Finset.mem_insert_of_mem y.property⟩ • (y : Freq s) = 0 :=
          by
          rw [← hc]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨k_star,
            Finset.mem_insert_self k_star V⟩ : V'))]
          rw [hc_star, zero_smul, zero_add]
          refine Finset.sum_bij (fun (y : V) _ =>
            (⟨y.val, Finset.mem_insert_of_mem y.property⟩ : V')) ?_ ?_ ?_ ?_
          · intro y _
            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
            intro heq
            have hval : y.val = k_star := congrArg Subtype.val heq
            exact hk_star_not_mem (hval ▸ y.property)
          · intro a _ b _ hab
            exact Subtype.ext (congrArg (Subtype.val : V' → Freq s) hab)
          · intro y hy
            have hyV : (y : Freq s) ∈ V := by
              rcases Finset.mem_insert.mp y.property with heq | hmem
              · exact absurd (Subtype.ext heq) (Finset.mem_erase.mp hy).1
              · exact hmem
            exact ⟨⟨y.val, hyV⟩, Finset.mem_univ _, Subtype.ext rfl⟩
          · intro _ _; rfl
        exact Fintype.linearIndependent_iff.mp hV.2.2 _ hsumV
      intro ⟨k, hk⟩
      rcases Finset.mem_insert.mp hk with rfl | hkV
      · exact hc_star
      · exact hc_V ⟨k, hkV⟩
  have hV'_height : finsetHeight V' ≤ L + 1 := by
    apply Finset.sup_le
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hkV
    · apply Finset.sup_le
      intro j _
      apply Finset.sup_le
      intro l hl
      rw [Finsupp.mem_support_iff] at hl
      by_cases hj : j = j₀
      · subst hj
        simp only [k_star, Pi.single_eq_same, Finsupp.single_apply] at hl
        split_ifs at hl with hlm
        · omega
        · exact absurd rfl hl
      · simp [k_star, Pi.single_eq_of_ne hj] at hl
    · exact le_trans (le_trans (Finset.le_sup (f := freqHeight) hkV) hVL) (Nat.le_succ L)
  have hprob_ineq : (2 : ℝ) ^ (-(m : ℤ)) * survivalProb G V ≤ survivalProb G V' := by
    rw [← survivalProbAt_eq_survivalProb G V (le_trans hmL (Nat.le_succ L))
          (le_trans hVL (Nat.le_succ L)),
        ← survivalProbAt_eq_survivalProb G V' (le_trans hmL (Nat.le_succ L)) hV'_height]
    unfold survivalProbAt
    let e := splitCoordTopRow hmL j₀
    let Base := ({ j : Fin s // j ≠ j₀ } → Scrambler (L + 1) m) × Scrambler L m
    let B : Finset Base :=
      Finset.univ.filter (fun base => AllSurviveAt G (e.symm (base, 0)) V)
    have hV_equiv :
        ∀ (base : Base) (v : Fin m → ZMod 2),
          AllSurviveAt G (e.symm (base, v)) V ↔ AllSurviveAt G (e.symm (base, 0)) V := by
      intro base v
      constructor <;> intro hS k hk
      · have h0 := evalFreqAt_splitCoordTopRow hmL j₀ G base v k
        rw [apply_eq_zero_of_finsetHeight_le hVL hk j₀ le_rfl, zero_smul, zero_add] at h0
        exact h0 ▸ hS k hk
      · have h0 := evalFreqAt_splitCoordTopRow hmL j₀ G base v k
        rw [apply_eq_zero_of_finsetHeight_le hVL hk j₀ le_rfl, zero_smul, zero_add] at h0
        exact h0.symm ▸ hS k hk
    have hcard_V :
        (Finset.univ.filter (fun M : Fin s → Scrambler (L + 1) m => AllSurviveAt G M V)).card =
          B.card * 2 ^ m := by
      rw [← Fintype.card_subtype, ← Fintype.card_subtype]
      have hcard_vec : Fintype.card (Fin m → ZMod 2) = 2 ^ m := by
        rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
      rw [← hcard_vec, ← Fintype.card_prod]
      apply Fintype.card_congr
      refine
        { toFun := fun ⟨M, hM⟩ =>
            (⟨(e M).1, by
              have hM' : AllSurviveAt G (e.symm (e M)) V := by simpa using hM
              exact (hV_equiv (e M).1 (e M).2).mp hM'⟩, (e M).2)
          invFun := fun ⟨⟨base, hbase⟩, v⟩ =>
            ⟨e.symm (base, v), (hV_equiv base v).mpr hbase⟩
          left_inv := fun ⟨M, _⟩ => Subtype.ext (e.symm_apply_apply M)
          right_inv := fun ⟨⟨base, _⟩, v⟩ => by
            dsimp only
            rw [Prod.mk.injEq]
            exact ⟨Subtype.ext (congrArg Prod.fst (e.apply_symm_apply (base, v))),
                   congrArg Prod.snd (e.apply_symm_apply (base, v))⟩ }
    have hcard_V' :
        B.card ≤
          (Finset.univ.filter (fun M : Fin s → Scrambler (L + 1) m => AllSurviveAt G M V')).card :=
            by
      rw [← Fintype.card_subtype, ← Fintype.card_subtype]
      refine Fintype.card_le_of_injective
        (fun ⟨base, hbase⟩ => ⟨e.symm (base, 0), ?_⟩) ?_
      · intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hkV
        · ext c
          simp only [evalFreqAt, evalFreqAtLinear, LinearMap.coe_mk, AddHom.coe_mk,
            Finset.sum_apply, Matrix.vecMul, dotProduct, Pi.zero_apply]
          rw [Finset.sum_eq_single j₀]
          · rw [Finset.sum_eq_single (Fin.last L)]
            · simp only [Matrix.mul_apply, e, splitCoordTopRow, Equiv.coe_fn_symm_mk,
                ↓reduceDIte, scramblerSnoc, Matrix.of_apply, Fin.val_last, lt_self_iff_false,
                Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero]
            · intro i _ hi
              have hne : i.val ≠ L := fun h => hi (Fin.ext (by dsimp [Fin.last]; omega))
              simp only [k_star, Pi.single_eq_same, Finsupp.single_apply, ite_eq_right hne,
                zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro j _ hj
            simp [k_star, Pi.single_eq_of_ne hj]
          · intro h; exact absurd (Finset.mem_univ _) h
        · exact hbase k hkV
      · rintro ⟨b₁, _⟩ ⟨b₂, _⟩ h
        have h1 : e.symm (b₁, 0) = e.symm (b₂, 0) := congrArg Subtype.val h
        have h2 := e.symm.injective h1
        exact Subtype.ext (congrArg Prod.fst h2)
    have htot_pos : (0 : ℝ) < (Fintype.card (Fin s → Scrambler (L + 1) m) : ℝ) := by
      rw [Fintype.card_fun]
      exact Nat.cast_pos.mpr (pow_pos (card_scrambler_pos (L + 1) m) _)
    rw [hcard_V, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hB : (B.card : ℝ) ≤
        ((Finset.univ.filter (fun M : Fin s → Scrambler (L + 1) m => AllSurviveAt G M V')).card :
          ℝ) := by
      exact_mod_cast hcard_V'
    have hmul : (2 : ℝ) ^ (-(m : ℤ)) * (((B.card : ℝ) * (2 : ℝ) ^ m) /
        (Fintype.card (Fin s → Scrambler (L + 1) m) : ℝ)) =
        (B.card : ℝ) / (Fintype.card (Fin s → Scrambler (L + 1) m) : ℝ) := by
      rw [zpow_neg, zpow_natCast]
      have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
      field_simp [h2m]
    rw [hmul]
    exact div_le_div_of_nonneg_right hB (le_of_lt htot_pos)
  have hpos' : 0 < survivalProb G V' :=
    lt_of_lt_of_le (mul_pos (two_zpow_pos (-(m : ℤ))) hpos) hprob_ineq
  have hlog_ineq : -(m : ℝ) + log2 (survivalProb G V) ≤ log2 (survivalProb G V') := by
    calc -(m : ℝ) + log2 (survivalProb G V)
        = ((-(m : ℤ) : ℤ) : ℝ) + log2 (survivalProb G V) := by push_cast; ring
      _ = log2 ((2 : ℝ) ^ (-(m : ℤ))) + log2 (survivalProb G V) := by rw [log2_two_zpow]
      _ = log2 ((2 : ℝ) ^ (-(m : ℤ)) * survivalProb G V) :=
          (log2_mul (two_zpow_pos _) hpos).symm
      _ ≤ log2 (survivalProb G V') :=
          log2_mono (mul_pos (two_zpow_pos _) hpos) hprob_ineq
  have hle_sup : log2 (survivalProb G V') ≤
      sSup { x : ℝ | ∃ W : Finset (Freq s),
        IsValidFreqSet (r + 1) W ∧ 0 < survivalProb G W ∧ x = log2 (survivalProb G W) } :=
    le_csSup (rankDeficiency_set_bddAbove G) ⟨V', hV'_valid, hpos', rfl⟩
  linarith

lemma rankDeficiency_mono {s m : ℕ} (hs : 1 ≤ s)
    (G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    rankDeficiency G r₁ ≤ rankDeficiency G r₂ := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (rankDeficiency_le_succ hs G)

/-- Pan's Case-1 high-bit inductive reduction: when all generating matrices `G j` are invertible
and `V ∈ 𝒱_{r+1}` contains a frequency with active bit `≥ m`, there exists `V₁ ∈ 𝒱_r` with
`ℙ(V) = 2^{-m} * ℙ(V₁)`. -/
theorem survivalProb_eq_inv_two_pow_mul_of_gt_m {s m r : ℕ}
    (G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) (hG : ∀ j, IsUnit (G j).det)
    {V : Finset (Freq s)} (hV : IsValidFreqSet (r + 1) V) (hgt : m < finsetHeight V) :
    ∃ V₁ : Finset (Freq s), IsValidFreqSet r V₁ ∧
      survivalProb G V = (2 : ℝ) ^ (-(m : ℤ)) * survivalProb G V₁ := by
  let L := finsetHeight V - 1
  have hmL : m ≤ L := by omega
  have hVL : finsetHeight V = L + 1 := by omega
  -- Extract `k₀ ∈ V` and `j₀ : Fin s` attaining the maximum bit height `L + 1`
  have hVne : V.Nonempty := Finset.card_pos.mp (by rw [hV.2.1]; omega)
  obtain ⟨k₀, hk₀V, hk₀_eq⟩ := Finset.exists_mem_eq_sup V hVne freqHeight
  have hk₀_h : freqHeight k₀ = L + 1 := by rw [← hk₀_eq]; exact hVL
  have hjsne : (Finset.univ : Finset (Fin s)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : freqHeight k₀ = 0 := by simp [freqHeight, hemp]
    omega
  obtain ⟨j₀, _, hj₀_eq⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin s)) hjsne
    (fun j : Fin s => (k₀ j).support.sup (fun n => n + 1))
  have hj₀_h : (k₀ j₀).support.sup (fun n => n + 1) = L + 1 := by
    rw [← hj₀_eq]; exact hk₀_h
  have hsupp_ne : (k₀ j₀).support.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hj₀_h
  obtain ⟨l₀, hl₀_mem, hl₀_eq⟩ := Finset.exists_mem_eq_sup (k₀ j₀).support hsupp_ne (fun n => n + 1)
  have hl₀_val : l₀ = L := by omega
  subst hl₀_val
  have hk₀_bit : k₀ j₀ L = 1 :=
    (zmod2_ne_zero_iff _).mp (Finsupp.mem_support_iff.mp hl₀_mem)
  -- Eliminate bit `(j₀, L)` from all other vectors in `V`
  let elim : Freq s → Freq s := fun k => if k = k₀ then k₀ else k + (k j₀ L) • k₀
  have helim_inj : Set.InjOn elim (V : Set (Freq s)) := by
    intro a ha b hb hab
    dsimp only [elim] at hab
    by_cases ha0 : a = k₀ <;> by_cases hb0 : b = k₀
    · rw [ha0, hb0]
    · simp only [ite_eq_left ha0, ite_eq_right hb0] at hab
      -- `k₀ = b + (b j₀ L) • k₀`, contradicting linear independence of `V`
      let c : V → ZMod 2 := fun y =>
        if y.val = b then 1 else if y.val = k₀ then (b j₀ L) + 1 else 0
      have hsum : ∑ y : V, c y • (y : Freq s) = 0 := by
        have hba : (⟨b, hb⟩ : V) ≠ ⟨k₀, hk₀V⟩ := fun h => hb0 (congrArg Subtype.val h)
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨b, hb⟩ : V)),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hba.symm,
              Finset.mem_univ (⟨k₀, hk₀V⟩ : V)⟩)]
        have hrest : ∑ y ∈ (Finset.univ.erase ⟨b, hb⟩).erase ⟨k₀, hk₀V⟩, c y • (y : Freq s) = 0 :=
          by
          apply Finset.sum_eq_zero
          intro y hy
          have h1 : y.val ≠ k₀ := fun h => (Finset.mem_erase.mp hy).1 (Subtype.ext h)
          have h2 : y.val ≠ b :=
            fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1 (Subtype.ext h)
          simp [c, h1, h2]
        rw [hrest, add_zero]
        have hcb : c ⟨b, hb⟩ = 1 := by simp [c]
        have hck : c ⟨k₀, hk₀V⟩ = b j₀ L + 1 := by simp [c, Ne.symm hb0]
        rw [hcb, hck, one_smul, add_smul, one_smul, ← add_assoc, ← hab]
        ext j l
        simp [zmod2_add_self]
      have hc0 := Fintype.linearIndependent_iff.mp hV.2.2 c hsum ⟨b, hb⟩
      simp [c] at hc0
    · simp only [ite_eq_right ha0, ite_eq_left hb0] at hab
      let c : V → ZMod 2 := fun y =>
        if y.val = a then 1 else if y.val = k₀ then (a j₀ L) + 1 else 0
      have hsum : ∑ y : V, c y • (y : Freq s) = 0 := by
        have hab' : (⟨a, ha⟩ : V) ≠ ⟨k₀, hk₀V⟩ := fun h => ha0 (congrArg Subtype.val h)
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨a, ha⟩ : V)),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab'.symm,
              Finset.mem_univ (⟨k₀, hk₀V⟩ : V)⟩)]
        have hrest : ∑ y ∈ (Finset.univ.erase ⟨a, ha⟩).erase ⟨k₀, hk₀V⟩, c y • (y : Freq s) = 0 :=
          by
          apply Finset.sum_eq_zero
          intro y hy
          have h1 : y.val ≠ k₀ := fun h => (Finset.mem_erase.mp hy).1 (Subtype.ext h)
          have h2 : y.val ≠ a :=
            fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1 (Subtype.ext h)
          simp [c, h1, h2]
        rw [hrest, add_zero]
        have hca : c ⟨a, ha⟩ = 1 := by simp [c]
        have hck : c ⟨k₀, hk₀V⟩ = a j₀ L + 1 := by simp [c, Ne.symm ha0]
        rw [hca, hck, one_smul, add_smul, one_smul, ← add_assoc, hab]
        ext j l
        simp [zmod2_add_self]
      have hc0 := Fintype.linearIndependent_iff.mp hV.2.2 c hsum ⟨a, ha⟩
      simp [c] at hc0
    · simp only [ite_eq_right ha0, ite_eq_right hb0] at hab
      by_contra hne
      let c : V → ZMod 2 := fun y =>
        if y.val = a then 1 else if y.val = b then 1 else if y.val = k₀ then a j₀ L + b j₀ L else 0
      have hsum : ∑ y : V, c y • (y : Freq s) = 0 := by
        have h1 : (⟨a, ha⟩ : V) ≠ ⟨b, hb⟩ := fun h => hne (congrArg Subtype.val h)
        have h2 : (⟨k₀, hk₀V⟩ : V) ≠ ⟨a, ha⟩ := fun h => ha0 (congrArg Subtype.val h).symm
        have h3 : (⟨k₀, hk₀V⟩ : V) ≠ ⟨b, hb⟩ := fun h => hb0 (congrArg Subtype.val h).symm
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨a, ha⟩ : V)),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h1.symm,
              Finset.mem_univ (⟨b, hb⟩ : V)⟩),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h3,
              Finset.mem_erase.mpr ⟨h2, Finset.mem_univ (⟨k₀, hk₀V⟩ : V)⟩⟩)]
        have hrest : ∑ y ∈ ((Finset.univ.erase ⟨a, ha⟩).erase ⟨b, hb⟩).erase ⟨k₀, hk₀V⟩,
            c y • (y : Freq s) = 0 := by
          apply Finset.sum_eq_zero
          intro y hy
          have hk' : y.val ≠ k₀ := fun h => (Finset.mem_erase.mp hy).1 (Subtype.ext h)
          have hb' : y.val ≠ b :=
            fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1 (Subtype.ext h)
          have ha' : y.val ≠ a :=
            fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2).1
            (Subtype.ext h)
          simp [c, ha', hb', hk']
        rw [hrest, add_zero]
        have hca : c ⟨a, ha⟩ = 1 := by simp [c]
        have hcb : c ⟨b, hb⟩ = 1 := by simp [c, Ne.symm hne]
        have hck : c ⟨k₀, hk₀V⟩ = a j₀ L + b j₀ L := by simp [c, Ne.symm ha0, Ne.symm hb0]
        rw [hca, hcb, hck, one_smul, one_smul, add_smul]
        ext j l
        have hjl : (a + (a j₀ L) • k₀) j l = (b + (b j₀ L) • k₀) j l := by rw [hab]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_apply,
          smul_apply, Pi.zero_apply, zero_apply] at hjl ⊢
        have hadd :=
          (zmod2_add_eq_zero_iff (a j l + a j₀ L * k₀ j l) (b j l + b j₀ L * k₀ j l)).mpr hjl
        calc a j l + (b j l + (a j₀ L * k₀ j l + b j₀ L * k₀ j l))
            = (a j l + a j₀ L * k₀ j l) + (b j l + b j₀ L * k₀ j l) := by ring
          _ = 0 := hadd
      have hc0 := Fintype.linearIndependent_iff.mp hV.2.2 c hsum ⟨a, ha⟩
      simp [c] at hc0
  let V' : Finset (Freq s) := V.image elim
  have hV'_card : V'.card = r + 1 := by
    rw [Finset.card_image_of_injOn helim_inj, hV.2.1]
  have hk₀V' : k₀ ∈ V' := by
    refine Finset.mem_image.mpr ⟨k₀, hk₀V, ?_⟩
    simp [elim]
  have hspan_eq :
      Submodule.span (ZMod 2) (V' : Set (Freq s)) =
        Submodule.span (ZMod 2) (V : Set (Freq s)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨k, hk, rfl⟩
      dsimp only [elim]
      split_ifs
      · exact Submodule.subset_span hk₀V
      · exact Submodule.add_mem _ (Submodule.subset_span hk)
          (Submodule.smul_mem _ _ (Submodule.subset_span hk₀V))
    · rw [Submodule.span_le]
      intro k hk
      by_cases hk0 : k = k₀
      · subst hk0
        exact Submodule.subset_span hk₀V'
      · have hmem : k + (k j₀ L) • k₀ ∈ V' :=
          Finset.mem_image.mpr ⟨k, hk, by simp [elim, hk0]⟩
        have hsum : (k + (k j₀ L) • k₀) + (k j₀ L) • k₀ = k := by
          ext j l
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_apply,
            smul_apply]
          rw [add_assoc, zmod2_add_self, add_zero]
        rw [← hsum]
        exact Submodule.add_mem _ (Submodule.subset_span hmem)
          (Submodule.smul_mem _ _ (Submodule.subset_span hk₀V'))
  have hV'_valid : IsValidFreqSet (r + 1) V' := by
    rw [isValidFreqSet_iff_card_and_finrank]
    refine ⟨hV'_card, ?_⟩
    rw [hspan_eq]
    exact (isValidFreqSet_iff_card_and_finrank.mp hV).2
  have hV'_height : finsetHeight V' ≤ L + 1 := by
    apply Finset.sup_le
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨k, hk, rfl⟩
    dsimp only [elim]
    split_ifs
    · exact le_of_eq hk₀_h
    · apply Finset.sup_le
      intro j _
      apply Finset.sup_le
      intro l hl
      rw [Finsupp.mem_support_iff] at hl
      by_contra hge
      have hl' : L + 1 ≤ l := by omega
      have h1 : k j l = 0 := apply_eq_zero_of_finsetHeight_le (le_of_eq hVL) hk j hl'
      have h2 : k₀ j l = 0 := apply_eq_zero_of_freqHeight_le (le_of_eq hk₀_h) j hl'
      simp [h1, h2] at hl
  let V₁ : Finset (Freq s) := V'.erase k₀
  have hV₁_valid : IsValidFreqSet r V₁ := by
    refine ⟨fun k hk => hV'_valid.1 k (Finset.mem_of_mem_erase hk), ?_, ?_⟩
    · rw [Finset.card_erase_of_mem hk₀V', hV'_card]
      omega
    · let ι : V₁ → V' := fun y => ⟨y.val, Finset.mem_of_mem_erase y.property⟩
      have hinj : Function.Injective ι := fun a b h =>
        Subtype.ext (show a.val = b.val from congrArg (Subtype.val : V' → Freq s) h)
      have hcomp : (fun y : V₁ => (y : Freq s)) = (fun y : V' => (y : Freq s)) ∘ ι := rfl
      rw [hcomp]
      exact hV'_valid.2.2.comp ι hinj
  have hV₁_height : finsetHeight V₁ ≤ L + 1 :=
    le_trans (Finset.sup_mono (Finset.erase_subset k₀ V')) hV'_height
  have hV₁_bit0 : ∀ k ∈ V₁, k j₀ L = 0 := by
    intro k hk
    have hk_ne : k ≠ k₀ := (Finset.mem_erase.mp hk).1
    rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hk) with ⟨u, huV, rfl⟩
    dsimp only [elim] at hk_ne ⊢
    split_ifs at hk_ne ⊢ with hu0
    · exact absurd rfl hk_ne
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_apply,
        smul_apply, hk₀_bit, mul_one, zmod2_add_self]
  refine ⟨V₁, hV₁_valid, ?_⟩
  rw [survivalProb_eq_of_span_eq G hspan_eq.symm]
  rw [← survivalProbAt_eq_survivalProb G V' (le_trans hmL (Nat.le_succ L)) hV'_height,
      ← survivalProbAt_eq_survivalProb G V₁ (le_trans hmL (Nat.le_succ L)) hV₁_height]
  unfold survivalProbAt
  let e := splitCoordTopRow hmL j₀
  let Base := ({ j : Fin s // j ≠ j₀ } → Scrambler (L + 1) m) × Scrambler L m
  let B : Finset Base :=
    Finset.univ.filter (fun base => AllSurviveAt G (e.symm (base, 0)) V₁)
  have hV₁_equiv :
      ∀ (base : Base) (v : Fin m → ZMod 2),
        AllSurviveAt G (e.symm (base, v)) V₁ ↔ AllSurviveAt G (e.symm (base, 0)) V₁ := by
    intro base v
    constructor <;> intro hS k hk
    · have h0 := evalFreqAt_splitCoordTopRow hmL j₀ G base v k
      rw [hV₁_bit0 k hk, zero_smul, zero_add] at h0
      exact h0 ▸ hS k hk
    · have h0 := evalFreqAt_splitCoordTopRow hmL j₀ G base v k
      rw [hV₁_bit0 k hk, zero_smul, zero_add] at h0
      exact h0.symm ▸ hS k hk
  have hcard_V₁ :
      (Finset.univ.filter (fun M : Fin s → Scrambler (L + 1) m => AllSurviveAt G M V₁)).card =
        B.card * 2 ^ m := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    have hcard_vec : Fintype.card (Fin m → ZMod 2) = 2 ^ m := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rw [← hcard_vec, ← Fintype.card_prod]
    apply Fintype.card_congr
    refine
      { toFun := fun ⟨M, hM⟩ =>
          (⟨(e M).1, by
            have hM' : AllSurviveAt G (e.symm (e M)) V₁ := by simpa using hM
            exact (hV₁_equiv (e M).1 (e M).2).mp hM'⟩, (e M).2)
        invFun := fun ⟨⟨base, hbase⟩, v⟩ =>
          ⟨e.symm (base, v), (hV₁_equiv base v).mpr hbase⟩
        left_inv := fun ⟨M, _⟩ => Subtype.ext (e.symm_apply_apply M)
        right_inv := fun ⟨⟨base, _⟩, v⟩ => by
          dsimp only
          rw [Prod.mk.injEq]
          exact ⟨Subtype.ext (congrArg Prod.fst (e.apply_symm_apply (base, v))),
                 congrArg Prod.snd (e.apply_symm_apply (base, v))⟩ }
  have hcard_V' :
      (Finset.univ.filter (fun M : Fin s → Scrambler (L + 1) m => AllSurviveAt G M V')).card =
        B.card := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    apply Fintype.card_congr
    refine
      { toFun := fun ⟨M, hM⟩ =>
          ⟨(e M).1, by
            have hM1 : AllSurviveAt G (e.symm (e M)) V₁ := by
              intro k hk
              simpa using hM k (Finset.mem_of_mem_erase hk)
            exact (hV₁_equiv (e M).1 (e M).2).mp hM1⟩
        invFun := fun ⟨base, hbase⟩ =>
          let v_sol : Fin m → ZMod 2 := evalFreqAt G (e.symm (base, 0)) k₀ ᵥ* (G j₀).adjugate
          ⟨e.symm (base, v_sol), by
            intro k hk
            by_cases hk0 : k = k₀
            · rw [hk0]
              rw [evalFreqAt_splitCoordTopRow hmL j₀ G base v_sol k₀, hk₀_bit, one_smul]
              have hv_eq : v_sol ᵥ* G j₀ = evalFreqAt G (e.symm (base, 0)) k₀ := by
                simp [v_sol, Matrix.vecMul_vecMul, adjugate_mul_eq_one_of_isUnit_det (hG j₀)]
              rw [hv_eq]
              ext c
              exact zmod2_add_self _
            · exact (hV₁_equiv base v_sol).mpr hbase k (Finset.mem_erase.mpr ⟨hk0, hk⟩)⟩
        left_inv := fun ⟨M, hM⟩ => by
          apply Subtype.ext
          have hM0 : evalFreqAt G (e.symm (e M)) k₀ = 0 := by simpa using hM k₀ hk₀V'
          rw [evalFreqAt_splitCoordTopRow hmL j₀ G (e M).1 (e M).2 k₀, hk₀_bit, one_smul] at hM0
          have hv : (e M).2 ᵥ* G j₀ = evalFreqAt G (e.symm ((e M).1, 0)) k₀ := by
            ext c
            exact (zmod2_add_eq_zero_iff _ _).mp (congrFun hM0 c)
          have hv2 : (e M).2 = evalFreqAt G (e.symm ((e M).1, 0)) k₀ ᵥ* (G j₀).adjugate := by
            rw [← hv, Matrix.vecMul_vecMul, mul_adjugate_eq_one_of_isUnit_det (hG j₀),
              Matrix.vecMul_one]
          change e.symm ((e M).1, _) = M
          rw [← hv2]
          exact e.symm_apply_apply M
        right_inv := fun ⟨base, _⟩ => by
          dsimp only
          apply Subtype.ext
          exact congrArg Prod.fst (e.apply_symm_apply (base, _)) }
  rw [hcard_V', hcard_V₁, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, zpow_neg, zpow_natCast]
  have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
  rw [mul_div_assoc', mul_comm (((2 : ℝ) ^ m)⁻¹), mul_assoc, mul_inv_cancel₀ h2m, mul_one]

/-- General Case-1 inductive lift: for invertible `G`, any monotone integer upper bound `B r`
proved on truncated sets `finsetHeight V ≤ m` automatically lifts to ALL `V ∈ 𝒱_r` (`E = ∞`). -/
theorem survivalProb_le_of_truncated_bound {s m : ℕ}
    (G : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) (hG : ∀ j, IsUnit (G j).det)
    (B : ℕ → ℤ) (hB0 : 0 ≤ B 0) (hBmono : ∀ r, B r ≤ B (r + 1))
    (htrunc : ∀ r ≥ 1, ∀ V : Finset (Freq s), IsValidFreqSet r V → finsetHeight V ≤ m →
      survivalProb G V ≤ (2 : ℝ) ^ (B r - (m * r : ℤ))) :
    ∀ r : ℕ, ∀ V : Finset (Freq s), IsValidFreqSet r V →
      survivalProb G V ≤ (2 : ℝ) ^ (B r - (m * r : ℤ)) := by
  intro r
  induction r with
  | zero =>
    intro V _
    calc survivalProb G V ≤ 1 := survivalProb_le_one G V
      _ = (2 : ℝ) ^ (0 : ℤ) := by simp
      _ ≤ (2 : ℝ) ^ (B 0 - (m * 0 : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
  | succ r ih =>
    intro V hV
    by_cases hle : finsetHeight V ≤ m
    · exact htrunc (r + 1) (by omega) V hV hle
    · push Not at hle
      obtain ⟨V₁, hV₁, hprob⟩ := survivalProb_eq_inv_two_pow_mul_of_gt_m G hG hV hle
      rw [hprob]
      have h1 := ih V₁ hV₁
      calc (2 : ℝ) ^ (-(m : ℤ)) * survivalProb G V₁
          ≤ (2 : ℝ) ^ (-(m : ℤ)) * (2 : ℝ) ^ (B r - (m * r : ℤ)) :=
            mul_le_mul_of_nonneg_left h1 (two_zpow_nonneg _)
        _ = (2 : ℝ) ^ (B r - (m * (r + 1) : ℤ)) := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
            congr 1; ring
        _ ≤ (2 : ℝ) ^ (B (r + 1) - (m * (r + 1) : ℤ)) := by
            apply zpow_le_zpow_right₀ (by norm_num)
            linarith [hBmono r]

/-- Exact `s = 1` characterization: for ANY invertible `G : Fin 1 → Matrix (Fin m) (Fin m) (ZMod 2)`
and ALL `m ≥ 1, r ≥ 1`, the exact `E = ∞` rank deficiency is `R_{m,r}(G) = 0`. -/
theorem exact_rankDeficiency_dim_one {m r : ℕ}
    (G : Fin 1 → Matrix (Fin m) (Fin m) (ZMod 2)) (hG : ∀ j, IsUnit (G j).det) :
    rankDeficiency G r = 0 := by
  have hle : rankDeficiency G r ≤ 0 := by
    rw [show (0 : ℝ) = ((0 : ℤ) : ℝ) by norm_num, rankDeficiency_le_int_iff (by omega) G 0]
    intro V hV
    refine survivalProb_le_of_truncated_bound G hG (fun _ => 0) le_rfl (fun _ => le_rfl) ?_ r V hV
    intro r' hr' W hW hWh
    have hWne : W.Nonempty := Finset.card_pos.mp (by rw [hW.2.1]; omega)
    rcases hWne with ⟨k, hkW⟩
    have hk_ne : k ≠ 0 := hW.1 k hkW
    have hzero : survivalProb G W = 0 := by
      rw [← survivalProbAt_eq_survivalProb G W le_rfl hWh]
      unfold survivalProbAt
      have hemp : Finset.univ.filter (fun M : Fin 1 → Scrambler m m => AllSurviveAt G M W) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro M _ hS
        have h0 := hS k hkW
        simp only [evalFreqAt, evalFreqAtLinear, LinearMap.coe_mk, AddHom.coe_mk,
          Fin.sum_univ_one] at h0
        rw [← Matrix.vecMul_vecMul] at h0
        have h1 : (fun i : Fin m => k 0 i.val) ᵥ* (M 0).val = 0 := by
          have := congrArg (fun w => w ᵥ* (G 0).adjugate) h0
          simpa [Matrix.vecMul_vecMul, Matrix.mul_assoc,
            mul_adjugate_eq_one_of_isUnit_det (hG 0)] using this
        have h2 := vecMul_eq_zero_of_unitLowerTri (M 0) h1
        apply hk_ne
        ext j l
        have hj : j = 0 := Fin.eq_zero j
        subst hj
        by_cases hl : l < m
        · exact congrFun h2 ⟨l, hl⟩
        · exact apply_eq_zero_of_finsetHeight_le hWh hkW 0 (by omega)
      rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
    rw [hzero]
    exact two_zpow_nonneg _
  have hge : 0 ≤ rankDeficiency G r := by
    -- Lower bound: high-bit witness `V₀ = {e_{0, m+i} | i < r}` survives with prob `2^{-mr}`
    -- (even simpler: at `r = 0`, `rankDeficiency G 0 = 0`, and `rankDeficiency` is monotone!)
    have h0 : rankDeficiency G 0 = 0 := by
      apply le_antisymm
      · rw [show (0 : ℝ) = ((0 : ℤ) : ℝ) by norm_num, rankDeficiency_le_int_iff (by omega) G 0]
        intro V _
        simpa using survivalProb_le_one G V
      · have hvalid0 : IsValidFreqSet (s := 1) 0 ∅ := by
          refine ⟨by simp, by simp, ?_⟩
          rw [Fintype.linearIndependent_iff]
          intro c _ x
          exact absurd x.property (Finset.notMem_empty _)
        have hprob0 : survivalProb G (∅ : Finset (Freq 1)) = 1 := by
          have hH : finsetHeight (∅ : Finset (Freq 1)) = 0 := by simp [finsetHeight]
          rw [← survivalProbAt_eq_survivalProb G ∅ le_rfl (by omega)]
          unfold survivalProbAt
          have hall : Finset.univ.filter (fun M : Fin 1 → Scrambler m m => AllSurviveAt G M ∅) =
              Finset.univ := by
            ext M; simp [AllSurviveAt]
          rw [hall, Finset.card_univ]
          have hpos : (Fintype.card (Fin 1 → Scrambler m m) : ℝ) ≠ 0 := by
            rw [Fintype.card_fun]
            exact ne_of_gt (Nat.cast_pos.mpr (pow_pos (card_scrambler_pos m m) _))
          exact div_self hpos
        have := le_rankDeficiency_of_valid G hvalid0 (p := 1) (by norm_num) (le_of_eq hprob0.symm)
        simpa [log2_one] using this
    exact h0 ▸ rankDeficiency_mono (by omega) G (Nat.zero_le r)
  exact le_antisymm hle hge

/-! ### Section 3: Exact `s = 2` Anti-Diagonal Upper Bound via Block-Peeling Induction -/

/-- The `m × m` anti-diagonal matrix `J_m` over `𝔽₂`, `(J_m)_{i,j} = δ_{i.rev, j}`. -/
def antiDiag (m : ℕ) : Matrix (Fin m) (Fin m) (ZMod 2) :=
  Matrix.of fun i j => if i.rev = j then 1 else 0

lemma antiDiag_mul_self (m : ℕ) : antiDiag m * antiDiag m = 1 := by
  ext i k
  simp only [Matrix.mul_apply, antiDiag, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single i.rev]
  · simp [Fin.rev_rev]
  · intro j _ hj
    simp [Ne.symm hj]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma isUnit_det_antiDiag (m : ℕ) : IsUnit (antiDiag m).det := by
  have h : (antiDiag m).det * (antiDiag m).det = 1 := by
    rw [← Matrix.det_mul, antiDiag_mul_self, Matrix.det_one]
  exact IsUnit.of_mul_eq_one _ h

lemma mul_antiDiag_apply {r m : ℕ} (A : Matrix (Fin r) (Fin m) (ZMod 2)) (i : Fin r) (k : Fin m) :
    (A * antiDiag m) i k = A i k.rev := by
  simp only [Matrix.mul_apply, antiDiag, Matrix.of_apply]
  rw [Finset.sum_eq_single k.rev]
  · simp [Fin.rev_rev]
  · intro j _ hj
    have hne : j.rev ≠ k := fun h => hj (by rw [← h, Fin.rev_rev])
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma antiDiag_mul_apply {m c : ℕ} (A : Matrix (Fin m) (Fin c) (ZMod 2)) (i : Fin m) (k : Fin c) :
    (antiDiag m * A) i k = A i.rev k := by
  simp only [Matrix.mul_apply, antiDiag, Matrix.of_apply]
  rw [Finset.sum_eq_single i.rev]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Predicate that `U ∈ 𝔽₂^{m × m}` is unit upper-triangular. -/
def IsUnitUpperTri {m : ℕ} (U : Matrix (Fin m) (Fin m) (ZMod 2)) : Prop :=
  (∀ i : Fin m, U i i = 1) ∧ (∀ (i c : Fin m), c.val < i.val → U i c = 0)

open Classical in
noncomputable instance instDecidableIsUnitUpperTri {m : ℕ}
    (U : Matrix (Fin m) (Fin m) (ZMod 2)) :
    Decidable (IsUnitUpperTri U) := by
  unfold IsUnitUpperTri
  infer_instance

/-- Unit upper-triangular `m × m` matrices over `𝔽₂`. -/
abbrev UnitUpper (m : ℕ) := { U : Matrix (Fin m) (Fin m) (ZMod 2) // IsUnitUpperTri U }

/-- Conjugation by `J_m` identifies unit lower-triangular matrices with unit upper-triangular
ones. -/
def unitLowerEquivUpper (m : ℕ) : Scrambler m m ≃ UnitUpper m where
  toFun L :=
    ⟨antiDiag m * L.val * antiDiag m,
     ⟨fun i => by
        rw [mul_antiDiag_apply, antiDiag_mul_apply]
        exact L.property.1 i.rev i.rev rfl,
      fun i c hlt => by
        rw [mul_antiDiag_apply, antiDiag_mul_apply]
        apply L.property.2 i.rev c.rev
        rw [Fin.val_rev, Fin.val_rev]
        omega⟩⟩
  invFun U :=
    ⟨antiDiag m * U.val * antiDiag m,
     ⟨fun i c heq => by
        have hic : i = c := Fin.ext heq
        subst hic
        rw [mul_antiDiag_apply, antiDiag_mul_apply]
        exact U.property.1 i.rev,
      fun i c hlt => by
        rw [mul_antiDiag_apply, antiDiag_mul_apply]
        apply U.property.2 i.rev c.rev
        rw [Fin.val_rev, Fin.val_rev]
        omega⟩⟩
  left_inv L := by
    apply Subtype.ext
    calc antiDiag m * (antiDiag m * L.val * antiDiag m) * antiDiag m
        = (antiDiag m * antiDiag m) * L.val * (antiDiag m * antiDiag m) := by
            simp only [Matrix.mul_assoc]
      _ = L.val := by rw [antiDiag_mul_self, Matrix.one_mul, Matrix.mul_one]
  right_inv U := by
    apply Subtype.ext
    calc antiDiag m * (antiDiag m * U.val * antiDiag m) * antiDiag m
        = (antiDiag m * antiDiag m) * U.val * (antiDiag m * antiDiag m) := by
            simp only [Matrix.mul_assoc]
      _ = U.val := by rw [antiDiag_mul_self, Matrix.one_mul, Matrix.mul_one]

/-- Block peeling of a `(m + 1) × (m + 1)` unit lower-triangular matrix into its top-left
`m × m` block and its bottom row `ℓ ∈ 𝔽₂^m`. -/
def unitLowerSnoc (m : ℕ) : Scrambler (m + 1) (m + 1) ≃ Scrambler m m × (Fin m → ZMod 2) where
  toFun L :=
    (⟨Matrix.of fun i j => L.val i.castSucc j.castSucc,
      ⟨fun i j heq => L.property.1 i.castSucc j.castSucc (by simpa using heq),
       fun i j hlt => L.property.2 i.castSucc j.castSucc (by simpa using hlt)⟩⟩,
     fun j => L.val (Fin.last m) j.castSucc)
  invFun p :=
    ⟨Matrix.of fun i j =>
      if hi : i.val < m then
        if hj : j.val < m then p.1.val ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else
        if hj : j.val < m then p.2 ⟨j.val, hj⟩ else 1,
     ⟨fun i j heq => by
        simp only [Matrix.of_apply]
        by_cases hi : i.val < m
        · have hj : j.val < m := by omega
          simp only [dite_eq_left hi, dite_eq_left hj]
          exact p.1.property.1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ heq
        · have hj : ¬ j.val < m := by omega
          simp [dite_eq_right hi, dite_eq_right hj],
      fun i j hlt => by
        have hi : i.val < m := by omega
        simp only [Matrix.of_apply, dite_eq_left hi]
        split_ifs with hj
        · exact p.1.property.2 ⟨i.val, hi⟩ ⟨j.val, hj⟩ hlt
        · rfl⟩⟩
  left_inv L := by
    apply Subtype.ext
    ext i j
    simp only [Matrix.of_apply]
    split_ifs with hi hj hj'
    · rfl
    · exact (L.property.2 i j (by omega)).symm
    · have hlast : i = Fin.last m := Fin.ext (by dsimp [Fin.last]; omega)
      rw [hlast]
      rfl
    · have heq : i.val = j.val := by omega
      exact (L.property.1 i j heq).symm
  right_inv p := by
    rcases p with ⟨L', ℓ⟩
    apply Prod.ext
    · apply Subtype.ext
      ext i j
      simp [Matrix.of_apply]
    · funext j
      simp [Matrix.of_apply]

/-- Block peeling of a `(m + 1) × (m + 1)` unit upper-triangular matrix into its top-left
`m × m` block and its last column `u ∈ 𝔽₂^m`. -/
def unitUpperSnoc (m : ℕ) : UnitUpper (m + 1) ≃ UnitUpper m × (Fin m → ZMod 2) where
  toFun U :=
    (⟨Matrix.of fun i j => U.val i.castSucc j.castSucc,
      ⟨fun i => U.property.1 i.castSucc,
       fun i j hlt => U.property.2 i.castSucc j.castSucc (by simpa using hlt)⟩⟩,
     fun i => U.val i.castSucc (Fin.last m))
  invFun p :=
    ⟨Matrix.of fun i j =>
      if hi : i.val < m then
        if hj : j.val < m then p.1.val ⟨i.val, hi⟩ ⟨j.val, hj⟩ else p.2 ⟨i.val, hi⟩
      else
        if hj : j.val < m then 0 else 1,
     ⟨fun i => by
        simp only [Matrix.of_apply]
        by_cases hi : i.val < m
        · simp only [dite_eq_left hi]
          exact p.1.property.1 ⟨i.val, hi⟩
        · simp [dite_eq_right hi],
      fun i j hlt => by
        have hj : j.val < m := by omega
        simp only [Matrix.of_apply]
        split_ifs with hi
        · exact p.1.property.2 ⟨i.val, hi⟩ ⟨j.val, hj⟩ hlt
        · simp⟩⟩
  left_inv U := by
    apply Subtype.ext
    ext i j
    simp only [Matrix.of_apply]
    split_ifs with hi hj hj'
    · rfl
    · have hlast : j = Fin.last m := Fin.ext (by dsimp [Fin.last]; omega)
      rw [hlast]
      rfl
    · exact (U.property.2 i j (by omega)).symm
    · have heq : i = j := Fin.ext (by omega)
      subst heq
      exact (U.property.1 i).symm
  right_inv p := by
    rcases p with ⟨U', u⟩
    apply Prod.ext
    · apply Subtype.ext
      ext i j
      simp [Matrix.of_apply]
    · funext i
      simp [Matrix.of_apply]

lemma card_scrambler_sq_mul_self (m : ℕ) :
    Fintype.card (Scrambler m m) * Fintype.card (Scrambler m m) = 2 ^ (m * (m - 1)) := by
  induction m with
  | zero =>
    have h1 : Fintype.card (Scrambler 0 0) = 1 := by
      rw [card_scrambler]
      have hemp : Fintype.card (FreePos 0 0) = 0 := by
        rw [Fintype.card_eq_zero_iff]
        exact ⟨fun p => Fin.elim0 p.val.1⟩
      rw [hemp, pow_zero]
    simp [h1]
  | succ k ih =>
    have hsnoc : Fintype.card (Scrambler (k + 1) (k + 1)) = Fintype.card (Scrambler k k) * 2 ^ k :=
      by
      rw [Fintype.card_congr (unitLowerSnoc k), Fintype.card_prod, Fintype.card_fun, ZMod.card,
        Fintype.card_fin]
    rw [hsnoc]
    calc (Fintype.card (Scrambler k k) * 2 ^ k) * (Fintype.card (Scrambler k k) * 2 ^ k)
        = (Fintype.card (Scrambler k k) * Fintype.card (Scrambler k k)) * (2 ^ k * 2 ^ k) := by ring
      _ = 2 ^ (k * (k - 1)) * 2 ^ (k + k) := by rw [ih, pow_add]
      _ = 2 ^ (k * (k - 1) + (k + k)) := by rw [← pow_add]
      _ = 2 ^ ((k + 1) * k) := by
          congr 1
          cases k with
          | zero => simp
          | succ n =>
            simp only [Nat.add_sub_cancel]
            ring

lemma dotProduct_vecMul_eq {r m : ℕ}
    (z : Fin r → ZMod 2) (W : Matrix (Fin r) (Fin m) (ZMod 2)) (u : Fin m → ZMod 2) :
    dotProduct (z ᵥ* W) u = dotProduct z (W *ᵥ u) := by
  simp only [dotProduct, Matrix.vecMul, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Row-injectivity of a matrix `W ∈ 𝔽₂^{r × m}` (`rank W = r`). -/
def RowInj {r m : ℕ} (W : Matrix (Fin r) (Fin m) (ZMod 2)) : Prop :=
  Function.Injective (fun z : Fin r → ZMod 2 => z ᵥ* W)

lemma rowInj_le {r m : ℕ} {W : Matrix (Fin r) (Fin m) (ZMod 2)} (hW : RowInj W) : r ≤ m := by
  have hcard := Fintype.card_le_of_injective _ hW
  rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin] at hcard
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hcard

lemma mulVec_surjective_of_rowInj {r m : ℕ} {W : Matrix (Fin r) (Fin m) (ZMod 2)}
    (hW : RowInj W) : Function.Surjective (Matrix.mulVecLin W) := by
  set f := Matrix.mulVecLin W
  set R := LinearMap.range f
  have hfin_eq : Module.finrank (ZMod 2) R = Module.finrank (ZMod 2) (Fin r → ZMod 2) := by
    have hle : Module.finrank (ZMod 2) R ≤ r := by
      have := Submodule.finrank_le R
      rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    by_contra hne
    have hlt : Module.finrank (ZMod 2) R < r := lt_of_le_of_ne hle hne
    let d := Module.finrank (ZMod 2) R
    let b := Module.finBasis (ZMod 2) R
    let evalR : (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) :=
      { toFun := fun z i => dotProduct z (b i).val
        map_add' := fun z₁ z₂ => by ext i; simp [add_dotProduct]
        map_smul' := fun a z => by ext i; simp [smul_dotProduct] }
    have hker_pos : 0 < Module.finrank (ZMod 2) (LinearMap.ker evalR) := by
      have hrk := LinearMap.finrank_range_add_finrank_ker evalR
      have hdom : Module.finrank (ZMod 2) (Fin r → ZMod 2) = r := by
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
      have hrg : Module.finrank (ZMod 2) (LinearMap.range evalR) ≤ d := by
        have := Submodule.finrank_le (LinearMap.range evalR)
        rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
      omega
    let bk := Module.finBasis (ZMod 2) (LinearMap.ker evalR)
    let z : Fin r → ZMod 2 := (bk ⟨0, hker_pos⟩).val
    have hz_ne : z ≠ 0 := by
      intro h0
      have hsub : bk ⟨0, hker_pos⟩ = 0 := Subtype.ext h0
      exact bk.ne_zero ⟨0, hker_pos⟩ hsub
    have hz_ker : ∀ i : Fin d, dotProduct z (b i).val = 0 := by
      intro i
      have := (bk ⟨0, hker_pos⟩).property
      rw [LinearMap.mem_ker] at this
      exact congrFun this i
    have hz_R : ∀ v : R, dotProduct z v.val = 0 := by
      intro v
      have hrepr : v = ∑ i : Fin d, b.repr v i • b i := (b.sum_repr v).symm
      have hval : v.val = ∑ i : Fin d, b.repr v i • (b i).val := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val hrepr
      rw [hval, dotProduct_sum]
      apply Finset.sum_eq_zero
      intro i _
      rw [dotProduct_smul, hz_ker i, smul_zero]
    have hzw : z ᵥ* W = 0 := by
      ext c
      have h1 : dotProduct (z ᵥ* W) (Pi.single c 1) = 0 := by
        rw [dotProduct_vecMul_eq]
        exact hz_R ⟨f (Pi.single c 1), ⟨Pi.single c 1, rfl⟩⟩
      simpa [dotProduct_single] using h1
    have hz0 : z = 0 := hW (by dsimp only; rw [hzw, Matrix.zero_vecMul])
    exact hz_ne hz0
  have htop : R = ⊤ := Submodule.eq_top_of_finrank_eq hfin_eq
  intro y
  have hy : y ∈ R := htop ▸ Submodule.mem_top
  exact LinearMap.mem_range.mp hy

/-- Affine fiber cardinality: for row-injective `W ∈ 𝔽₂^{r × m}`, every fiber `{u | W *ᵥ u = y}`
has exact cardinality `2 ^ (m - r)`. -/
lemma card_mulVec_eq_of_rowInj {r m : ℕ} {W : Matrix (Fin r) (Fin m) (ZMod 2)}
    (hW : RowInj W) (y : Fin r → ZMod 2) :
    Fintype.card { u : Fin m → ZMod 2 // W *ᵥ u = y } = 2 ^ (m - r) := by
  have hsurj := mulVec_surjective_of_rowInj hW
  obtain ⟨u₀, hu₀⟩ := hsurj y
  change W *ᵥ u₀ = y at hu₀
  let f := Matrix.mulVecLin W
  let : Fintype (LinearMap.ker f) := Fintype.ofFinite _
  have hequiv : { u : Fin m → ZMod 2 // W *ᵥ u = y } ≃ LinearMap.ker f :=
    { toFun := fun ⟨u, hu⟩ =>
        ⟨u + u₀, by
          rw [LinearMap.mem_ker, map_add]
          change W *ᵥ u + W *ᵥ u₀ = 0
          rw [hu, hu₀]
          ext i; exact zmod2_add_self _⟩
      invFun := fun ⟨v, hv⟩ =>
        ⟨v + u₀, by
          have hv' : W *ᵥ v = 0 := LinearMap.mem_ker.mp hv
          change f (v + u₀) = y
          rw [map_add]
          change W *ᵥ v + W *ᵥ u₀ = y
          rw [hv', hu₀, zero_add]⟩
      left_inv := fun ⟨u, _⟩ => by
        apply Subtype.ext
        ext c
        simp only [Pi.add_apply]
        rw [add_assoc, zmod2_add_self, add_zero]
      right_inv := fun ⟨v, _⟩ => by
        apply Subtype.ext
        ext c
        simp only [Pi.add_apply]
        rw [add_assoc, zmod2_add_self, add_zero] }
  rw [Fintype.card_congr hequiv, card_eq_two_pow_finrank]
  congr 1
  have hrk := LinearMap.finrank_range_add_finrank_ker f
  have hdom : Module.finrank (ZMod 2) (Fin m → ZMod 2) = m := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hrg : Module.finrank (ZMod 2) (LinearMap.range f) = r := by
    have htop : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr hsurj
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  omega

lemma mul_unitLowerSnoc_last {r m : ℕ} (K : Matrix (Fin r) (Fin (m + 1)) (ZMod 2))
    (L' : Scrambler m m) (ℓ : Fin m → ZMod 2) (i : Fin r) :
    (K * ((unitLowerSnoc m).symm (L', ℓ)).val) i (Fin.last m) = K i (Fin.last m) := by
  simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, unitLowerSnoc, Equiv.coe_fn_symm_mk,
    Matrix.of_apply, Fin.val_castSucc, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
  rw [Finset.sum_eq_zero (fun x _ => by simp [x.isLt]), zero_add, mul_one]

lemma mul_unitLowerSnoc_castSucc {r m : ℕ} (K : Matrix (Fin r) (Fin (m + 1)) (ZMod 2))
    (L' : Scrambler m m) (ℓ : Fin m → ZMod 2) (i : Fin r) (j : Fin m) :
    (K * ((unitLowerSnoc m).symm (L', ℓ)).val) i j.castSucc =
      ((Matrix.of fun (a : Fin r) (b : Fin m) => K a b.castSucc) * L'.val) i j +
        K i (Fin.last m) * ℓ j := by
  simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, unitLowerSnoc, Equiv.coe_fn_symm_mk,
    Matrix.of_apply, Fin.val_castSucc, Fin.val_last, lt_self_iff_false, ↓reduceDIte, j.isLt]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [x.isLt]

lemma mul_unitUpperSnoc_last {r m : ℕ} (W : Matrix (Fin r) (Fin (m + 1)) (ZMod 2))
    (U' : UnitUpper m) (u : Fin m → ZMod 2) (i : Fin r) :
    (W * ((unitUpperSnoc m).symm (U', u)).val) i (Fin.last m) =
      ((Matrix.of fun (a : Fin r) (b : Fin m) => W a b.castSucc) *ᵥ u) i + W i (Fin.last m) := by
  simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, unitUpperSnoc,
    Equiv.coe_fn_symm_mk, Matrix.of_apply, Fin.val_castSucc, Fin.val_last, lt_self_iff_false,
    ↓reduceDIte, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [x.isLt]

lemma mul_unitUpperSnoc_castSucc {r m : ℕ} (W : Matrix (Fin r) (Fin (m + 1)) (ZMod 2))
    (U' : UnitUpper m) (u : Fin m → ZMod 2) (i : Fin r) (j : Fin m) :
    (W * ((unitUpperSnoc m).symm (U', u)).val) i j.castSucc =
      ((Matrix.of fun (a : Fin r) (b : Fin m) => W a b.castSucc) * U'.val) i j := by
  simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, unitUpperSnoc, Equiv.coe_fn_symm_mk,
    Matrix.of_apply, Fin.val_castSucc, Fin.val_last, lt_self_iff_false, ↓reduceDIte, j.isLt,
    mul_zero, add_zero]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [x.isLt]


end SolveAll.LinearScramblingRankDeficiency

end

end Papers.scrambling_rank
