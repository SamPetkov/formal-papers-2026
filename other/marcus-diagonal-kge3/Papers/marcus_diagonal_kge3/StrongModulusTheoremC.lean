module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Strong Modulus Marcus Block-Permanent Inequality for All Block Counts with
Diagonal Blocks of Size at Least Three, and an All-Rank Generalization of Chollet's Conjecture",
Hexagon 2612.01991v1 (2026), https://hexagonmath.org/2612.01991v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/marcus-diagonal-kge3-lean/tree/b23dd4302dca7913a5a98f9a54d991d943fde064
-/

public import Papers.marcus_diagonal_kge3.StrongModulusTheoremB

/-!
# Strong Modulus Marcus Inequality: Theorem 1.3 (k = 2, Nonnegative Block Permanents)
-/

namespace Papers.marcus_diagonal_kge3

@[expose] public section

open scoped Matrix BigOperators ComplexOrder
open Real Set Filter Topology

namespace MarcusDiagonal

/-! ### Section 5: Non-Strict Boundary Adaptation & Theorem C (`k = 2`, `G_{ab} ≥ 0`) -/

/-- Random permutation distribution `ℙ(σ = π) = (∏_i C_{i, π(i)}) / per(C)`. -/
noncomputable def permProb {m : ℕ} (C : Matrix (Fin m) (Fin m) ℝ) (σ : Equiv.Perm (Fin m)) : ℝ :=
  (∏ i : Fin m, C i (σ i)) / C.permanent

/-- Marginal probability `p_{ab} = ℙ(σ(a) = b)`. -/
noncomputable def permMarginal {m : ℕ} (C : Matrix (Fin m) (Fin m) ℝ) (a b : Fin m) : ℝ :=
  ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))).filter (fun σ => σ a = b), permProb C σ

/-- Off-diagonal probability `m_a = 1 - p_{aa} = ℙ(σ(a) ≠ a)`. -/
noncomputable def permOffDiagProb {m : ℕ} (C : Matrix (Fin m) (Fin m) ℝ) (a : Fin m) : ℝ :=
  1 - permMarginal C a a

lemma perm_eq_sum_row_real {m : ℕ} (C : Matrix (Fin m) (Fin m) ℝ) :
    C.permanent = ∑ σ : Equiv.Perm (Fin m), ∏ i : Fin m, C i (σ i) := by
  unfold Matrix.permanent
  rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin m)))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Equiv.prod_comp σ]
  refine Finset.prod_congr rfl fun i _ => by simp

lemma permProb_sum_one {m : ℕ} {C : Matrix (Fin m) (Fin m) ℝ} (hpos : 0 < C.permanent) :
    ∑ σ : Equiv.Perm (Fin m), permProb C σ = 1 := by
  unfold permProb
  rw [← Finset.sum_div, ← perm_eq_sum_row_real, div_self hpos.ne']

lemma permProb_nonneg {m : ℕ} {C : Matrix (Fin m) (Fin m) ℝ}
    (hnn : ∀ a b, 0 ≤ C a b) (hpos : 0 < C.permanent) (σ : Equiv.Perm (Fin m)) :
    0 ≤ permProb C σ :=
  div_nonneg (Finset.prod_nonneg fun i _ => hnn i (σ i)) (le_of_lt hpos)

lemma permMarginal_nonneg {m : ℕ} {C : Matrix (Fin m) (Fin m) ℝ}
    (hnn : ∀ a b, 0 ≤ C a b) (hpos : 0 < C.permanent) (a b : Fin m) :
    0 ≤ permMarginal C a b :=
  Finset.sum_nonneg fun σ _ => permProb_nonneg hnn hpos σ

lemma permMarginal_symm {m : ℕ} {C : Matrix (Fin m) (Fin m) ℝ}
    (hsymm : ∀ a b, C a b = C b a) (a b : Fin m) :
    permMarginal C a b = permMarginal C b a := by
  unfold permMarginal
  refine Finset.sum_bij (fun σ _ => σ.symm) ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    exact σ.symm_apply_eq.mpr hσ.symm
  · intro σ₁ _ σ₂ _ h; exact Equiv.symm_bijective.injective h
  · intro τ hτ
    refine ⟨τ.symm, ?_, τ.symm_symm⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    exact τ.symm_apply_eq.mpr hτ.symm
  · intro σ _
    unfold permProb
    congr 1
    rw [← Equiv.prod_comp σ.symm]
    refine Finset.prod_congr rfl fun i _ => by
      simp only [Equiv.apply_symm_apply]
      exact hsymm _ _

lemma permMarginal_row_sum_one {m : ℕ} {C : Matrix (Fin m) (Fin m) ℝ}
    (hpos : 0 < C.permanent) (a : Fin m) :
    ∑ b : Fin m, permMarginal C a b = 1 := by
  unfold permMarginal
  rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
  exact permProb_sum_one hpos

lemma permOffDiagProb_eq_sum {m : ℕ} {C : Matrix (Fin m) (Fin m) ℝ}
    (hpos : 0 < C.permanent) (a : Fin m) :
    permOffDiagProb C a = ∑ b ∈ Finset.univ.erase a, permMarginal C a b := by
  unfold permOffDiagProb
  have h := permMarginal_row_sum_one hpos a
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at h
  linarith

lemma permMarginal_le_offDiag {m : ℕ} {C : Matrix (Fin m) (Fin m) ℝ}
    (hnn : ∀ a b, 0 ≤ C a b) (hpos : 0 < C.permanent) {a b : Fin m} (hab : a ≠ b) :
    permMarginal C a b ≤ permOffDiagProb C a := by
  rw [permOffDiagProb_eq_sum hpos a]
  exact Finset.single_le_sum (fun x _ => permMarginal_nonneg hnn hpos a x)
    (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)

lemma permMarginal_zero_of_entry_zero {m : ℕ} {C : Matrix (Fin m) (Fin m) ℝ}
    {a b : Fin m} (h0 : C a b = 0) : permMarginal C a b = 0 := by
  unfold permMarginal permProb
  refine Finset.sum_eq_zero fun σ hσ => ?_
  have hσa : σ a = b := (Finset.mem_filter.mp hσ).2
  have hp0 : ∏ i : Fin m, C i (σ i) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ a) (by rw [hσa, h0])
  rw [hp0, zero_div]

lemma permOffDiagProb_mem_Ioo {m : ℕ} {C : Matrix (Fin m) (Fin m) ℝ}
    (hsymm : ∀ a b, C a b = C b a) (hnn : ∀ a b, 0 ≤ C a b) (hdiag : ∀ a, C a a = 1)
    (hpos_deg : ∀ a : Fin m, 0 < ∑ b ∈ Finset.univ.erase a, C a b) (a : Fin m) :
    0 < permOffDiagProb C a ∧ permOffDiagProb C a < 1 := by
  have hC_ge1 : 1 ≤ C.permanent := by
    rw [perm_eq_sum_row_real]
    have h1 : (1 : ℝ) = ∏ i : Fin m, C i ((1 : Equiv.Perm (Fin m)) i) := by simp [hdiag]
    rw [h1]
    exact Finset.single_le_sum (fun σ _ => Finset.prod_nonneg fun i _ => hnn i (σ i))
      (Finset.mem_univ (1 : Equiv.Perm (Fin m)))
  have hC_pos : 0 < C.permanent := by linarith
  -- `p_{aa} ≥ 1 / per(C) > 0`, so `m_a = 1 - p_{aa} < 1`
  have hpaa_pos : 0 < permMarginal C a a := by
    unfold permMarginal
    have h1 : permProb C 1 ≤ ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => σ a = a),
      permProb C σ :=
      Finset.single_le_sum (fun σ _ => permProb_nonneg hnn hC_pos σ) (by simp)
    have hprob1 : 0 < permProb C 1 := by
      unfold permProb; simp [hdiag, hC_pos]
    exact lt_of_lt_of_le hprob1 h1
  -- Some `b ≠ a` has `C a b > 0`; transposition `swap a b` gives `p_{ab} ≥ C_{ab}^2 / per(C) > 0`
  have hex_b : ∃ b ∈ Finset.univ.erase a, 0 < C a b := by
    by_contra hall
    push Not at hall
    have hle0 : ∑ b ∈ Finset.univ.erase a, C a b ≤ 0 := Finset.sum_nonpos hall
    linarith [hpos_deg a]
  obtain ⟨b, hb_mem, hCab_pos⟩ := hex_b
  have hab : a ≠ b := (Finset.mem_erase.mp hb_mem).1.symm
  have hpab_pos : 0 < permMarginal C a b := by
    unfold permMarginal
    let τ : Equiv.Perm (Fin m) := Equiv.swap a b
    have hτ_mem : τ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => σ a = b) := by
      simp [τ]
    have hle := Finset.single_le_sum (fun σ _ => permProb_nonneg hnn hC_pos σ) hτ_mem
    have hprob : 0 < permProb C τ := by
      unfold permProb
      apply div_pos _ hC_pos
      refine Finset.prod_pos fun i _ => ?_
      by_cases hia : i = a
      · subst hia; simpa [τ] using hCab_pos
      · by_cases hib : i = b
        · rw [hib]; simpa [τ, hsymm b a] using hCab_pos
        · simp [τ, Equiv.swap_apply_of_ne_of_ne hia hib, hdiag i]
    exact lt_of_lt_of_le hprob hle
  have hma_pos : 0 < permOffDiagProb C a :=
    lt_of_lt_of_le hpab_pos (permMarginal_le_offDiag hnn hC_pos hab)
  exact ⟨hma_pos, by unfold permOffDiagProb; linarith⟩

/-- Helper for `perm_union_bound`: exact formula for the probability mass of permutations
    sending `(a, b)` to `(q₁, q₂)` when `{q₁, q₂} = {a, b}`. -/
private lemma perm_union_bound_branch {m : ℕ} {C : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ}
    {a b q₁ q₂ : Fin (m + 2)} (hab : a ≠ b)
    (hq : (q₁ = a ∧ q₂ = b) ∨ (q₁ = b ∧ q₂ = a)) :
    (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (m + 2)) => σ a = q₁ ∧ σ b = q₂),
      permProb C σ) =
      C a q₁ * C b q₂ * ((deletePairReal C hab).permanent / C.permanent) := by
  let T : Finset (Fin (m + 2)) := (Finset.univ.erase a).erase b
  have hT : T.card = m := by simpa [T] using card_erase_erase_eq hab
  let eT : Fin m ≃ T := (T.equivFinOfCardEq hT).symm
  have hq_ne : q₁ ≠ q₂ := by
    rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hab
    · exact hab.symm
  have hq_set : ∀ x : Fin (m + 2), x ∈ T ↔ x ≠ q₁ ∧ x ≠ q₂ := by
    intro x
    simp only [T, Finset.mem_erase, Finset.mem_univ, and_true]
    rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  unfold permProb
  rw [← Finset.sum_div, ← mul_div_assoc]
  congr 1
  rw [deletePairReal, perm_eq_sum_row_real, Finset.mul_sum]
  let mkP : Equiv.Perm (Fin m) → Equiv.Perm (Fin (m + 2)) := fun τ =>
    Equiv.ofBijective
      (fun x => if h1 : x = a then q₁ else if h2 : x = b then q₂
        else (eT (τ (eT.symm ⟨x, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1,
          Finset.mem_univ x⟩⟩⟩))).val)
      (Finite.injective_iff_bijective.mp (by
        intro x y hxy
        by_cases hx1 : x = a
        · by_cases hy1 : y = a
          · exact hx1.trans hy1.symm
          · by_cases hy2 : y = b
            · simp only [hx1, hy2, hab.symm, ↓reduceDIte] at hxy
              exact (hq_ne hxy).elim
            · simp only [hx1, hy1, hy2, ↓reduceDIte] at hxy
              have hm := (eT (τ (eT.symm ⟨y, Finset.mem_erase.mpr ⟨hy2,
                Finset.mem_erase.mpr ⟨hy1, Finset.mem_univ y⟩⟩⟩))).property
              rw [← hxy] at hm; exact ((hq_set q₁).mp hm).1 rfl |>.elim
        · by_cases hx2 : x = b
          · by_cases hy1 : y = a
            · simp only [hx2, hy1, hab.symm, ↓reduceDIte] at hxy
              exact (hq_ne hxy.symm).elim
            · by_cases hy2 : y = b
              · exact hx2.trans hy2.symm
              · simp only [hx2, hy1, hy2, hab.symm, ↓reduceDIte] at hxy
                have hm := (eT (τ (eT.symm ⟨y, Finset.mem_erase.mpr ⟨hy2,
                  Finset.mem_erase.mpr ⟨hy1, Finset.mem_univ y⟩⟩⟩))).property
                rw [← hxy] at hm; exact ((hq_set q₂).mp hm).2 rfl |>.elim
          · by_cases hy1 : y = a
            · simp only [hx1, hx2, hy1, ↓reduceDIte] at hxy
              have hm := (eT (τ (eT.symm ⟨x, Finset.mem_erase.mpr ⟨hx2,
                Finset.mem_erase.mpr ⟨hx1, Finset.mem_univ x⟩⟩⟩))).property
              rw [hxy] at hm; exact ((hq_set q₁).mp hm).1 rfl |>.elim
            · by_cases hy2 : y = b
              · simp only [hx1, hx2, hy2, hab.symm, ↓reduceDIte] at hxy
                have hm := (eT (τ (eT.symm ⟨x, Finset.mem_erase.mpr ⟨hx2,
                  Finset.mem_erase.mpr ⟨hx1, Finset.mem_univ x⟩⟩⟩))).property
                rw [hxy] at hm; exact ((hq_set q₂).mp hm).2 rfl |>.elim
              · simp only [hx1, hx2, hy1, hy2, ↓reduceDIte] at hxy
                exact congrArg Subtype.val (eT.symm.injective (τ.injective (eT.injective
                  (Subtype.ext hxy))))))
  symm
  refine Finset.sum_bij (fun τ _ => mkP τ) ?_ ?_ ?_ ?_
  · intro τ _; simp only [Finset.mem_filter, Finset.mem_univ, mkP, Equiv.ofBijective_apply,
      ↓reduceDIte, hab.symm, and_self]
  · intro τ₁ _ τ₂ _ hEq
    ext r
    have hr := (eT r).property
    have hne2 : (eT r).val ≠ b := (Finset.mem_erase.mp hr).1
    have hne1 : (eT r).val ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
    have h1 := congrArg (fun g : Equiv.Perm (Fin (m + 2)) => g (eT r).val) hEq
    simp only [mkP, Equiv.ofBijective_apply, hne1, hne2, ↓reduceDIte] at h1
    have hsub : (⟨(eT r).val, Finset.mem_erase.mpr ⟨hne2, Finset.mem_erase.mpr ⟨hne1,
      Finset.mem_univ _⟩⟩⟩ : T) = eT r :=
      Subtype.ext rfl
    rw [hsub, Equiv.symm_apply_apply] at h1
    exact congrArg Fin.val (eT.injective (Subtype.ext h1))
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    have hmaps : ∀ r : Fin m, σ (eT r).val ∈ T := fun r => by
      rw [hq_set]
      have hr := (eT r).property
      have hne2 : (eT r).val ≠ b := (Finset.mem_erase.mp hr).1
      have hne1 : (eT r).val ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      exact ⟨fun h => hne1 (σ.injective (h.trans hσ.1.symm)),
             fun h => hne2 (σ.injective (h.trans hσ.2.symm))⟩
    let f : Fin m → Fin m := fun r => eT.symm ⟨σ (eT r).val, hmaps r⟩
    have hfinj : Function.Injective f := fun r₁ r₂ h =>
      eT.injective (Subtype.ext (σ.injective (congrArg Subtype.val (eT.symm.injective h))))
    let τ : Equiv.Perm (Fin m) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
    refine ⟨τ, Finset.mem_univ _, ?_⟩
    ext x
    by_cases hx1 : x = a
    · subst hx1; simp [mkP, hσ.1]
    · by_cases hx2 : x = b
      · subst hx2; simp [mkP, hx1, hσ.2]
      · simp only [mkP, Equiv.ofBijective_apply, hx1, hx2, ↓reduceDIte, τ, f,
        Equiv.apply_symm_apply]
  · intro τ _
    have huniv : (Finset.univ : Finset (Fin (m + 2))) = insert a (insert b T) := by
      ext x
      simp only [T, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ]
      by_cases h1 : x = a <;> by_cases h2 : x = b <;> simp [h1, h2]
    have ha_not : a ∉ insert b T := by simp [T, hab]
    have hb_not : b ∉ T := by simp [T]
    conv_rhs => rw [huniv]
    rw [Finset.prod_insert ha_not, Finset.prod_insert hb_not, ← mul_assoc]
    have hm1 : mkP τ a = q₁ := by simp [mkP]
    have hm2 : mkP τ b = q₂ := by simp [mkP, hab.symm]
    rw [hm1, hm2]
    congr 1
    have hattach : (∏ x ∈ T, C x (mkP τ x)) = ∏ x : T, C x.val (mkP τ x.val) := by
      rw [← Finset.prod_attach T (fun x => C x (mkP τ x))]; rfl
    rw [hattach, ← Equiv.prod_comp eT]
    refine Finset.prod_congr rfl fun r _ => ?_
    have hr := (eT r).property
    have hne2 : (eT r).val ≠ b := (Finset.mem_erase.mp hr).1
    have hne1 : (eT r).val ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
    simp only [Matrix.submatrix_apply, mkP, Equiv.ofBijective_apply, hne1, hne2, ↓reduceDIte]
    have hsub : (⟨(eT r).val, Finset.mem_erase.mpr ⟨hne2, Finset.mem_erase.mpr ⟨hne1,
      Finset.mem_univ _⟩⟩⟩ : T) = eT r :=
      Subtype.ext rfl
    rw [hsub, Equiv.symm_apply_apply]

/-- **Union Bound (Zhang Eq. 2.11 — Proved Directly in Lean 4):**
    For distinct `a ≠ b` in `Fin (m + 2)`, letting `δ = per(C[-{a, b}]) / per(C)`,
    `1 - (1 + C_{ab}^2) * δ ≤ m_a + m_b - 2 p_{ab}`. -/
lemma perm_union_bound {m : ℕ} {C : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ}
    (hsymm : ∀ x y, C x y = C y x) (hnn : ∀ x y, 0 ≤ C x y) (hdiag : ∀ x, C x x = 1)
    (hpos : 0 < C.permanent) {a b : Fin (m + 2)} (hab : a ≠ b) :
    1 - (1 + C a b ^ 2) * ((deletePairReal C hab).permanent / C.permanent) ≤
      permOffDiagProb C a + permOffDiagProb C b - 2 * permMarginal C a b := by
  let S_inv : Finset (Equiv.Perm (Fin (m + 2))) :=
    Finset.univ.filter (fun σ => (σ a = a ∧ σ b = b) ∨ (σ a = b ∧ σ b = a))
  let S_a : Finset (Equiv.Perm (Fin (m + 2))) :=
    Finset.univ.filter (fun σ => σ a ≠ a ∧ σ a ≠ b)
  let S_b : Finset (Equiv.Perm (Fin (m + 2))) :=
    Finset.univ.filter (fun σ => σ b ≠ a ∧ σ b ≠ b)
  have hcover : (Finset.univ : Finset (Equiv.Perm (Fin (m + 2)))) ⊆ S_inv ∪ S_a ∪ S_b := by
    intro σ _
    simp only [Finset.mem_union, S_inv, S_a, S_b, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases ha1 : σ a = a
    · by_cases hb2 : σ b = b
      · left; left; left; exact ⟨ha1, hb2⟩
      · right; refine ⟨fun h => hab (σ.injective (ha1.trans h.symm)), hb2⟩
    · by_cases ha2 : σ a = b
      · by_cases hb1 : σ b = a
        · left; left; right; exact ⟨ha2, hb1⟩
        · right; refine ⟨hb1, fun h => hab (σ.injective (ha2.trans h.symm))⟩
      · left; right; exact ⟨ha1, ha2⟩
  have hsum_union_le : ∀ {s₁ s₂ : Finset (Equiv.Perm (Fin (m + 2)))},
      ∑ σ ∈ s₁ ∪ s₂, permProb C σ ≤ (∑ σ ∈ s₁, permProb C σ) + (∑ σ ∈ s₂, permProb C σ) := by
    intro s₁ s₂
    have h1 := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := permProb C)
    have h2 : 0 ≤ ∑ σ ∈ s₁ ∩ s₂, permProb C σ :=
      Finset.sum_nonneg fun σ _ => permProb_nonneg hnn hpos σ
    linarith
  have hsum_cover : (1 : ℝ) ≤
      (∑ σ ∈ S_inv, permProb C σ) + (∑ σ ∈ S_a, permProb C σ) + (∑ σ ∈ S_b, permProb C σ) := by
    rw [← permProb_sum_one hpos]
    calc ∑ σ : Equiv.Perm (Fin (m + 2)), permProb C σ
        ≤ ∑ σ ∈ S_inv ∪ S_a ∪ S_b, permProb C σ :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover (fun σ _ _ => permProb_nonneg hnn hpos σ)
      _ ≤ (∑ σ ∈ S_inv ∪ S_a, permProb C σ) + (∑ σ ∈ S_b, permProb C σ) := hsum_union_le
      _ ≤ (∑ σ ∈ S_inv, permProb C σ) + (∑ σ ∈ S_a, permProb C σ) + (∑ σ ∈ S_b, permProb C σ) := by
          linarith [hsum_union_le (s₁ := S_inv) (s₂ := S_a)]
  have hSa : ∑ σ ∈ S_a, permProb C σ = permOffDiagProb C a - permMarginal C a b := by
    have hdisj : Disjoint S_a (Finset.univ.filter (fun σ : Equiv.Perm (Fin (m + 2)) => σ a = a ∨
      σ a = b)) := by
      rw [Finset.disjoint_left]; intro σ h1 h2
      simp only [S_a, Finset.mem_filter] at h1 h2; tauto
    have hunion : S_a ∪ Finset.univ.filter (fun σ : Equiv.Perm (Fin (m + 2)) => σ a = a ∨ σ a = b) =
      Finset.univ := by
      ext σ; simp only [S_a, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]; tauto
    have hsplit : Finset.univ.filter (fun σ : Equiv.Perm (Fin (m + 2)) => σ a = a ∨ σ a = b) =
        Finset.univ.filter (fun σ => σ a = a) ∪ Finset.univ.filter (fun σ => σ a = b) := by
      ext σ; simp
    have hdisj2 : Disjoint (Finset.univ.filter (fun σ : Equiv.Perm (Fin (m + 2)) => σ a = a))
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin (m + 2)) => σ a = b)) := by
      rw [Finset.disjoint_left]; intro σ h1 h2
      simp only [Finset.mem_filter] at h1 h2; exact hab (h1.2.symm.trans h2.2)
    have htot := permProb_sum_one hpos
    rw [← hunion, Finset.sum_union hdisj, hsplit, Finset.sum_union hdisj2] at htot
    unfold permOffDiagProb permMarginal
    linarith
  have hSb : ∑ σ ∈ S_b, permProb C σ = permOffDiagProb C b - permMarginal C a b := by
    have hdisj : Disjoint S_b (Finset.univ.filter (fun σ : Equiv.Perm (Fin (m + 2)) => σ b = b ∨
      σ b = a)) := by
      rw [Finset.disjoint_left]; intro σ h1 h2
      simp only [S_b, Finset.mem_filter] at h1 h2; tauto
    have hunion : S_b ∪ Finset.univ.filter (fun σ : Equiv.Perm (Fin (m + 2)) => σ b = b ∨ σ b = a) =
      Finset.univ := by
      ext σ; simp only [S_b, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]; tauto
    have hsplit : Finset.univ.filter (fun σ : Equiv.Perm (Fin (m + 2)) => σ b = b ∨ σ b = a) =
        Finset.univ.filter (fun σ => σ b = b) ∪ Finset.univ.filter (fun σ => σ b = a) := by
      ext σ; simp
    have hdisj2 : Disjoint (Finset.univ.filter (fun σ : Equiv.Perm (Fin (m + 2)) => σ b = b))
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin (m + 2)) => σ b = a)) := by
      rw [Finset.disjoint_left]; intro σ h1 h2
      simp only [Finset.mem_filter] at h1 h2; exact hab (h2.2.symm.trans h1.2)
    have htot := permProb_sum_one hpos
    rw [← hunion, Finset.sum_union hdisj, hsplit, Finset.sum_union hdisj2] at htot
    rw [permMarginal_symm hsymm a b]
    unfold permOffDiagProb permMarginal
    linarith
  have hSinv : ∑ σ ∈ S_inv, permProb C σ =
      (1 + C a b ^ 2) * ((deletePairReal C hab).permanent / C.permanent) := by
    let F₁ := Finset.univ.filter (fun σ : Equiv.Perm (Fin (m + 2)) => σ a = a ∧ σ b = b)
    let F₂ := Finset.univ.filter (fun σ : Equiv.Perm (Fin (m + 2)) => σ a = b ∧ σ b = a)
    have hSinv_eq : S_inv = F₁ ∪ F₂ := by ext σ; simp [S_inv, F₁, F₂]
    have hdisj : Disjoint F₁ F₂ := by
      rw [Finset.disjoint_left]; intro σ h1 h2
      simp only [F₁, F₂, Finset.mem_filter] at h1 h2; exact hab (h1.2.1.symm.trans h2.2.1)
    rw [hSinv_eq, Finset.sum_union hdisj,
      perm_union_bound_branch (C := C) hab (Or.inl ⟨rfl, rfl⟩),
      perm_union_bound_branch (C := C) hab (Or.inr ⟨rfl, rfl⟩),
      hdiag a, hdiag b, hsymm b a]
    ring
  linarith

/-- **Zhang Lemma 2.1 + Eqs. (2.9)–(2.10) (Gaussian–Fock Wick Marginal Bound):**
    For any PSD correlation matrix `C` with nonnegative entries (`C_{aa} = 1`, `C.PosSemidef`)
    and distinct `a ≠ b`, letting `δ = per(C[-{a,b}]) / per(C)`,
    `p_{ab}^2 ≤ C_{ab}^2 * m_a * δ` and `δ ≤ min (1 - m_a) (1 - m_b)`. -/
def ZhangWickMarginalBound : Prop :=
  ∀ {m : ℕ} (C : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ),
    (C.map (Complex.ofReal)).PosSemidef →
    (∀ x y, C x y = C y x) → (∀ x y, 0 ≤ C x y) → (∀ x, C x x = 1) →
    0 < C.permanent →
    ∀ {a b : Fin (m + 2)} (hab : a ≠ b),
      let δ := (deletePairReal C hab).permanent / C.permanent
      permMarginal C a b ^ 2 ≤ C a b ^ 2 * permOffDiagProb C a * δ ∧
      δ ≤ min (1 - permOffDiagProb C a) (1 - permOffDiagProb C b)

/-- **Zhang Lemma 1.5 + Lemma B.1 (`arXiv:2612.07595v1`):**
    This interface uses the **non-strict** bound
    `p_{ab} ≤ √m_a * min (1/2) (r_a / (r_a + 21/20))`, and assumes a **strict** entropy
    bound `log per(C) < ∑_a g(r_a)` via Lemma B.1! -/
def ZhangLemma15EntropyStrict : Prop :=
  ∀ {m : ℕ} (_hm : 1 ≤ m) (C : Matrix (Fin m) (Fin m) ℝ),
    (∀ x y, C x y = C y x) → (∀ x y, 0 ≤ C x y) → (∀ x, C x x = 1) →
    (∀ a, 0 < permOffDiagProb C a ∧ permOffDiagProb C a < 1) →
    ∀ (r : Fin m → ℝ), (∀ a, 0 < r a) →
      (∀ a, r a * uOfR (r a) = ∑ b ∈ Finset.univ.erase a, C a b * uOfR (r b)) →
      (∀ a, r a ≤ 2 → permOffDiagProb C a ≤ (r a) ^ 2 / (1 + (r a) ^ 2)) →
      (∀ a b, a ≠ b → permMarginal C a b ≤
        Real.sqrt (permOffDiagProb C a) * min (1 / 2) (r a / (r a + 21 / 20))) →
      Real.log C.permanent < ∑ a : Fin m, gFn (r a)

/-! #### Zhang Lemma A.1 — Proved Completely Directly in Lean 4! -/

lemma hasDerivAt_uOfR {r : ℝ} (hr : 0 < r) :
    HasDerivAt uOfR (uOfR r * (2 * xOfR r + 1) / (r * (1 + r) * (xOfR r + 1) * (xOfR r + 2))) r :=
      by
  have h1r : (1 + r : ℝ) ≠ 0 := by linarith
  have hx := xOfR_pos hr
  have hq := (hasDerivAt_xOfR hr).fun_div ((hasDerivAt_id r).const_add 1) h1r
  have hfn : (fun y : ℝ => xOfR y / (1 + id y)) = uOfR := rfl
  rw [hfn] at hq
  convert hq using 1
  dsimp [id, uOfR]
  have hr_eq : r = xOfR r ^ 2 / (1 + xOfR r) := (rOfX_xOfR (le_of_lt hr)).symm
  set x := xOfR r
  clear_value x
  have h1x : (1 + x : ℝ) ≠ 0 := by linarith
  have h2x : (x + 2 : ℝ) ≠ 0 := by linarith
  rw [hr_eq]
  have h1rx : (1 + x ^ 2 / (1 + x) : ℝ) ≠ 0 := by positivity
  field_simp [hx.ne', h1x, h2x, h1rx]
  ring

/-- **Zhang Lemma A.1 (Part 1):** `r ↦ r / (u(r) √(1 + r^2))` is strictly increasing on `(0, 2]`. -/
lemma zhang_lemmaA1_mono :
    StrictMonoOn (fun r => r / (uOfR r * Real.sqrt (1 + r ^ 2))) (Ioc 0 2) := by
  let L : ℝ → ℝ := fun r => Real.log r - Real.log (uOfR r) - (1 / 2 : ℝ) * Real.log (1 + r ^ 2)
  have hL_mono : StrictMonoOn L (Ioc 0 2) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc 0 2)
    · intro r hr
      have hr0 : 0 < r := hr.1
      have hu0 : 0 < uOfR r := uOfR_pos hr0
      have h1r2 : 0 < 1 + r ^ 2 := by positivity
      have hd1 : HasDerivAt Real.log (1 / r) r := by
        simpa [one_div] using Real.hasDerivAt_log hr0.ne'
      have hd2 := (hasDerivAt_uOfR hr0).log hu0.ne'
      have hsq : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * r) r := by
        simpa using (hasDerivAt_pow 2 r).const_add 1
      have hd3 := (hsq.log h1r2.ne').const_mul (1 / 2 : ℝ)
      exact ((hd1.fun_sub hd2).fun_sub hd3).continuousAt.continuousWithinAt
    · intro r hr
      rw [interior_Ioc] at hr
      have hr0 : 0 < r := hr.1
      have hr2 : r ≤ 2 := le_of_lt hr.2
      have hu0 : 0 < uOfR r := uOfR_pos hr0
      have hx0 : 0 < xOfR r := xOfR_pos hr0
      have h1r2 : 0 < 1 + r ^ 2 := by positivity
      have hd1 : HasDerivAt Real.log (1 / r) r := by
        simpa [one_div] using Real.hasDerivAt_log hr0.ne'
      have hd2 : HasDerivAt (fun y => Real.log (uOfR y))
          ((2 * xOfR r + 1) / (r * (1 + r) * (xOfR r + 1) * (xOfR r + 2))) r := by
        convert (hasDerivAt_uOfR hr0).log hu0.ne' using 1
        field_simp [hu0.ne', hr0.ne', show (1 + r : ℝ) ≠ 0 by linarith,
          show (xOfR r + 1 : ℝ) ≠ 0 by linarith, show (xOfR r + 2 : ℝ) ≠ 0 by linarith]
      have hd3 : HasDerivAt (fun y => (1 / 2 : ℝ) * Real.log (1 + y ^ 2)) (r / (1 + r ^ 2)) r := by
        have hsq : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * r) r := by
          simpa using (hasDerivAt_pow 2 r).const_add 1
        convert (hsq.log h1r2.ne').const_mul (1 / 2 : ℝ) using 1
        field_simp [h1r2.ne']
      rw [((hd1.fun_sub hd2).fun_sub hd3).deriv]
      -- Bound `(2x + 1)/((x + 1)(x + 2)) < 4/7`
      have h47 : (2 * xOfR r + 1) / ((xOfR r + 1) * (xOfR r + 2)) < 4 / 7 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        have : 0 < 4 * xOfR r ^ 2 - 2 * xOfR r + 1 := by nlinarith [sq_nonneg (2 * xOfR r - 1 / 2)]
        linarith
      have hstep : (2 * xOfR r + 1) / (r * (1 + r) * (xOfR r + 1) * (xOfR r + 2)) <
          4 / (7 * r * (1 + r)) := by
        have hL : (2 * xOfR r + 1) / (r * (1 + r) * (xOfR r + 1) * (xOfR r + 2)) =
            (1 / (r * (1 + r))) * ((2 * xOfR r + 1) / ((xOfR r + 1) * (xOfR r + 2))) := by
          field_simp [hr0.ne', show (1 + r : ℝ) ≠ 0 by linarith,
            show (xOfR r + 1 : ℝ) ≠ 0 by linarith, show (xOfR r + 2 : ℝ) ≠ 0 by linarith]
        have hR : 4 / (7 * r * (1 + r)) = (1 / (r * (1 + r))) * (4 / 7) := by
          field_simp [hr0.ne', show (1 + r : ℝ) ≠ 0 by linarith]
        rw [hL, hR]
        exact mul_lt_mul_of_pos_left h47 (by positivity)
      have hrat : 0 < 1 / r - 4 / (7 * r * (1 + r)) - r / (1 + r ^ 2) := by
        have halg : 1 / r - 4 / (7 * r * (1 + r)) - r / (1 + r ^ 2) =
            (3 + 7 * r - 4 * r ^ 2) / (7 * r * (1 + r) * (1 + r ^ 2)) := by
          field_simp [hr0.ne', show (1 + r : ℝ) ≠ 0 by linarith, h1r2.ne']; ring
        rw [halg]
        apply div_pos _ (by positivity)
        -- `3 + 7r - 4r^2 ≥ 1` on `[0, 2]` since `3 + 7r - 4r^2 - 1 = 2 + r*(7 - 4r)`? Wait: `= 1 +
        -- (2 - r)*(4r + 1)`!
        have : 3 + 7 * r - 4 * r ^ 2 = 1 + (2 - r) * (4 * r + 1) := by ring
        nlinarith
      linarith
  intro r₁ hr₁ r₂ hr₂ hlt
  have h1 : 0 < r₁ / (uOfR r₁ * Real.sqrt (1 + r₁ ^ 2)) :=
    div_pos hr₁.1 (mul_pos (uOfR_pos hr₁.1) (Real.sqrt_pos.mpr (by positivity)))
  have h2 : 0 < r₂ / (uOfR r₂ * Real.sqrt (1 + r₂ ^ 2)) :=
    div_pos hr₂.1 (mul_pos (uOfR_pos hr₂.1) (Real.sqrt_pos.mpr (by positivity)))
  rw [← Real.log_lt_log_iff h1 h2]
  have hlog_eq : ∀ r > (0 : ℝ), Real.log (r / (uOfR r * Real.sqrt (1 + r ^ 2))) = L r := by
    intro r hr0
    rw [Real.log_div hr0.ne' (mul_ne_zero (uOfR_pos hr0).ne' (Real.sqrt_pos.mpr (by
      positivity)).ne'),
        Real.log_mul (uOfR_pos hr0).ne' (Real.sqrt_pos.mpr (by positivity)).ne',
        Real.log_sqrt (by positivity)]
    dsimp [L]; ring
  rw [hlog_eq r₁ hr₁.1, hlog_eq r₂ hr₂.1]
  exact hL_mono hr₁ hr₂ hlt

/-- **Zhang Lemma A.1 (Part 2):** For `0 < r < 21/20`, `(21/20) u(r) < u(4r/3)` and
    `16 r^2 / (9 + 16 r^2) < (4/3) r / (r + 21/20)`. -/
lemma zhang_lemmaA1_bounds {r : ℝ} (hr0 : 0 < r) (hrlam : r < 21 / 20) :
    (21 / 20 : ℝ) * uOfR r < uOfR (4 * r / 3) ∧
    16 * r ^ 2 / (9 + 16 * r ^ 2) < (4 / 3 : ℝ) * (r / (r + 21 / 20)) := by
  constructor
  · -- Prove `log(u(4r/3)) - log(u(r)) > (2/5) log((4r + 4)/(4r + 3)) ≥ (2/5) log(41/36) >`
    -- `log(21/20)`
    let F : ℝ → ℝ := fun y => Real.log (uOfR y) - (2 / 5 : ℝ) * Real.log (y / (1 + y))
    have hF_mono : StrictMonoOn F (Icc r (4 * r / 3)) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      · intro y hy
        have hy0 : 0 < y := by linarith [hy.1]
        have hu0 : 0 < uOfR y := uOfR_pos hy0
        have hd1 := (hasDerivAt_uOfR hy0).log hu0.ne'
        have hq : HasDerivAt (fun s => s / (1 + s)) (1 / (1 + y) ^ 2) y := by
          convert (hasDerivAt_id' y).fun_div ((hasDerivAt_id' y).const_add 1) (by linarith) using 1
          ring
        have hd2 := (hq.log (by positivity)).const_mul (2 / 5 : ℝ)
        exact (hd1.fun_sub hd2).continuousAt.continuousWithinAt
      · intro y hy
        rw [interior_Icc] at hy
        have hy0 : 0 < y := by linarith [hy.1]
        have hy75 : y ≤ 7 / 5 := by linarith [hy.2]
        have hu0 : 0 < uOfR y := uOfR_pos hy0
        have hx0 : 0 < xOfR y := xOfR_pos hy0
        have hx115 : xOfR y < 11 / 5 := by
          have h1 : xOfR (rOfX (11 / 5)) = 11 / 5 := xOfR_rOfX (by norm_num)
          rw [← h1]
          apply xOfR_strictMonoOn (le_of_lt hy0) (by unfold rOfX; norm_num)
          have : (7 / 5 : ℝ) < rOfX (11 / 5) := by unfold rOfX; norm_num
          linarith
        have hd1 : HasDerivAt (fun s => Real.log (uOfR s))
            ((2 * xOfR y + 1) / (y * (1 + y) * (xOfR y + 1) * (xOfR y + 2))) y := by
          convert (hasDerivAt_uOfR hy0).log hu0.ne' using 1
          field_simp [hu0.ne', hy0.ne', show (1 + y : ℝ) ≠ 0 by linarith,
            show (xOfR y + 1 : ℝ) ≠ 0 by linarith, show (xOfR y + 2 : ℝ) ≠ 0 by linarith]
        have hd2 : HasDerivAt (fun s => (2 / 5 : ℝ) * Real.log (s / (1 + s)))
            (2 / (5 * y * (1 + y))) y := by
          have hq : HasDerivAt (fun s => s / (1 + s)) (1 / (1 + y) ^ 2) y := by
            convert (hasDerivAt_id' y).fun_div ((hasDerivAt_id' y).const_add 1) (by linarith)
              using 1
            ring
          convert (hq.log (by positivity)).const_mul (2 / 5 : ℝ) using 1
          field_simp [hy0.ne', show (1 + y : ℝ) ≠ 0 by linarith]
        rw [(hd1.fun_sub hd2).deriv]
        have h25 : 2 / 5 < (2 * xOfR y + 1) / ((xOfR y + 1) * (xOfR y + 2)) := by
          rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
          have : 0 < 3 - 2 * (xOfR y - 1) ^ 2 := by nlinarith
          linarith
        have hL : (2 * xOfR y + 1) / (y * (1 + y) * (xOfR y + 1) * (xOfR y + 2)) =
            (1 / (y * (1 + y))) * ((2 * xOfR y + 1) / ((xOfR y + 1) * (xOfR y + 2))) := by
          field_simp [hy0.ne', show (1 + y : ℝ) ≠ 0 by linarith,
            show (xOfR y + 1 : ℝ) ≠ 0 by linarith, show (xOfR y + 2 : ℝ) ≠ 0 by linarith]
        have hR : 2 / (5 * y * (1 + y)) = (1 / (y * (1 + y))) * (2 / 5) := by
          field_simp [hy0.ne', show (1 + y : ℝ) ≠ 0 by linarith]
        rw [hL, hR, ← mul_sub]
        exact mul_pos (by positivity) (by linarith)
    have hlt :=
      hF_mono (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith)) (by linarith)
    dsimp only [F] at hlt
    have hratio : ((4 * r / 3) / (1 + 4 * r / 3)) / (r / (1 + r)) = (4 * r + 4) / (4 * r + 3) := by
      field_simp [hr0.ne', show (1 + r : ℝ) ≠ 0 by linarith, show (4 * r +
        3 : ℝ) ≠ 0 by linarith]; ring
    have hlog_diff : Real.log ((4 * r / 3) / (1 + 4 * r / 3)) - Real.log (r / (1 + r)) =
        Real.log ((4 * r + 4) / (4 * r + 3)) := by
      rw [← Real.log_div (by positivity) (by positivity), hratio]
    have hfrac_ge : (41 / 36 : ℝ) < (4 * r + 4) / (4 * r + 3) := by
      rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
    have hlog_ge : Real.log (41 / 36 : ℝ) < Real.log ((4 * r + 4) / (4 * r + 3)) :=
      Real.log_lt_log (by norm_num) hfrac_ge
    have hpow_cmp : Real.log (21 / 20 : ℝ) < (2 / 5 : ℝ) * Real.log (41 / 36 : ℝ) := by
      have hpow : ((21 / 20 : ℝ) ^ 5) < ((41 / 36 : ℝ) ^ 2) := by norm_num
      have hlog := Real.log_lt_log (by positivity) hpow
      rw [Real.log_pow, Real.log_pow] at hlog
      push_cast at hlog
      linarith
    have hlog_u : Real.log ((21 / 20 : ℝ) * uOfR r) < Real.log (uOfR (4 * r / 3)) := by
      rw [Real.log_mul (by norm_num) (uOfR_pos hr0).ne']
      linarith
    exact (Real.log_lt_log_iff (mul_pos (by norm_num) (uOfR_pos hr0)) (uOfR_pos (by linarith))).mp
      hlog_u
  · rw [div_lt_iff₀ (by positivity)]
    have h1 : (4 / 3 : ℝ) * (r / (r + 21 / 20)) * (9 + 16 * r ^ 2) - 16 * r ^ 2 =
        4 * r * (4 * r ^ 2 - 12 * (21 / 20) * r + 9) / (3 * (r + 21 / 20)) := by
      field_simp [show (r + 21 / 20 : ℝ) ≠ 0 by linarith]; ring
    have hq : 0 < 4 * r ^ 2 - 12 * (21 / 20 : ℝ) * r + 9 := by
      have hrew : 4 * r ^ 2 - 12 * (21 / 20 : ℝ) * r + 9 =
          4 * (21 / 20 - r) ^ 2 + (42 / 10) * (21 / 20 - r) + 9 / 50 := by ring
      have hdiff : 0 < 21 / 20 - r := by linarith
      rw [hrew]; positivity
    have hpos : 0 < 4 * r * (4 * r ^ 2 - 12 * (21 / 20) * r + 9) / (3 * (r + 21 / 20)) := by
      apply div_pos (mul_pos (by linarith) hq) (by linarith)
    linarith

/-- **Non-Strict Propagation of Zhang Lemma 2.2:**
    From `ZhangWickMarginalBound` AND **non-strict** `δ ≤ 1 / (1 + C_{ab})^2`, we obtain
    Eq. (2.2) unchanged, non-strict Eq. (2.3), and non-strict Eq. (2.4). -/
lemma zhang_lemma22_nonstrict (hWick : ZhangWickMarginalBound)
    {m : ℕ} {C : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ}
    (hC_psd : (C.map (Complex.ofReal)).PosSemidef)
    (hsymm : ∀ x y, C x y = C y x) (hnn : ∀ x y, 0 ≤ C x y) (hdiag : ∀ x, C x x = 1)
    (hpos : 0 < C.permanent)
    {a b : Fin (m + 2)} (hab : a ≠ b)
    (hdelta : (deletePairReal C hab).permanent / C.permanent ≤ 1 / (1 + C a b) ^ 2) :
    permMarginal C a b ^ 2 ≤
      C a b ^ 2 * min (permOffDiagProb C a * (1 - permOffDiagProb C b))
                      (permOffDiagProb C b * (1 - permOffDiagProb C a)) ∧
    permMarginal C a b ≤ C a b * Real.sqrt (permOffDiagProb C a) / (1 + C a b) ∧
    2 * C a b / (1 + C a b) ^ 2 ≤
      permOffDiagProb C a + permOffDiagProb C b - 2 * permMarginal C a b := by
  obtain ⟨hW1, hW2⟩ := hWick C hC_psd hsymm hnn hdiag hpos hab
  obtain ⟨hW1', _⟩ := hWick C hC_psd hsymm hnn hdiag hpos hab.symm
  have hsym_p := permMarginal_symm hsymm a b
  have hsym_c := hsymm a b
  -- Also `deletePairReal C hab` and `deletePairReal C hab.symm` have the same permanent!
  have hdel_eq : (deletePairReal C hab.symm).permanent = (deletePairReal C hab).permanent := by
    unfold deletePairReal
    have hT_eq : ((Finset.univ.erase b).erase a : Finset (Fin (m + 2))) =
      (Finset.univ.erase a).erase b :=
      Finset.erase_right_comm
    have hT1 : ((Finset.univ.erase b).erase a : Finset (Fin (m + 2))).card = m := by
      simpa using card_erase_erase_eq hab.symm
    have hT2 : ((Finset.univ.erase a).erase b : Finset (Fin (m + 2))).card = m := by
      simpa using card_erase_erase_eq hab
    let e1 : Fin m ≃ ((Finset.univ.erase b).erase a : Finset (Fin (m + 2))) :=
      (((Finset.univ.erase b).erase a).equivFinOfCardEq hT1).symm
    let e2 : Fin m ≃ ((Finset.univ.erase a).erase b : Finset (Fin (m + 2))) :=
      (((Finset.univ.erase a).erase b).equivFinOfCardEq hT2).symm
    let eEq : ((Finset.univ.erase b).erase a : Finset (Fin (m + 2))) ≃
        ((Finset.univ.erase a).erase b : Finset (Fin (m + 2))) :=
      Equiv.subtypeEquivRight (fun x => by rw [hT_eq])
    let eFin : Fin m ≃ Fin m := (e2.trans eEq.symm).trans e1.symm
    rw [← perm_submatrix_equiv_real _ eFin]
    congr 1; ext i j
    have hval : ∀ k : Fin m, ((Finset.equivFinOfCardEq hT1).symm (eFin k)).val =
        ((Finset.equivFinOfCardEq hT2).symm k).val := fun k => by
      dsimp only [eFin, e1, e2, eEq, Equiv.trans_apply]
      rw [Equiv.apply_symm_apply]
      rfl
    simp only [Matrix.submatrix_apply]
    exact congrArg₂ C (hval i) (hval j)
  have hma_nn : 0 ≤ permOffDiagProb C a := by
    rw [permOffDiagProb_eq_sum hpos a]
    exact Finset.sum_nonneg fun x _ => permMarginal_nonneg hnn hpos a x
  have hmb_nn : 0 ≤ permOffDiagProb C b := by
    rw [permOffDiagProb_eq_sum hpos b]
    exact Finset.sum_nonneg fun x _ => permMarginal_nonneg hnn hpos b x
  have hc_nn : 0 ≤ C a b := hnn a b
  have h22_1 : permMarginal C a b ^ 2 ≤ C a b ^ 2 * (permOffDiagProb C a * (1 -
    permOffDiagProb C b)) := by
    calc permMarginal C a b ^ 2
        ≤ C a b ^ 2 * permOffDiagProb C a * ((deletePairReal C hab).permanent / C.permanent) := hW1
      _ ≤ C a b ^ 2 * permOffDiagProb C a * (1 - permOffDiagProb C b) :=
          mul_le_mul_of_nonneg_left (le_trans hW2 (min_le_right _ _)) (by positivity)
      _ = C a b ^ 2 * (permOffDiagProb C a * (1 - permOffDiagProb C b)) := by ring
  have h22_2 : permMarginal C a b ^ 2 ≤ C a b ^ 2 * (permOffDiagProb C b * (1 -
    permOffDiagProb C a)) := by
    rw [hsym_p, hsym_c]
    calc permMarginal C b a ^ 2
        ≤ C b a ^ 2 * permOffDiagProb C b * ((deletePairReal C hab.symm).permanent / C.permanent) :=
          hW1'
      _ = C b a ^ 2 * permOffDiagProb C b * ((deletePairReal C hab).permanent / C.permanent) := by
        rw [hdel_eq]
      _ ≤ C b a ^ 2 * permOffDiagProb C b * (1 - permOffDiagProb C a) :=
          mul_le_mul_of_nonneg_left (le_trans hW2 (min_le_left _ _)) (by positivity)
      _ = C b a ^ 2 * (permOffDiagProb C b * (1 - permOffDiagProb C a)) := by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_min_of_nonneg _ _ (sq_nonneg _)]
    exact le_min h22_1 h22_2
  · have hsq : permMarginal C a b ^ 2 ≤ (C a b * Real.sqrt (permOffDiagProb C a) / (1 +
    C a b)) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt hma_nn]
      have h1 := le_trans hW1 (mul_le_mul_of_nonneg_left hdelta (by positivity))
      have hrew : C a b ^ 2 * permOffDiagProb C a * (1 / (1 + C a b) ^ 2) =
          C a b ^ 2 * permOffDiagProb C a / (1 + C a b) ^ 2 := by ring
      linarith
    have hnn_l : 0 ≤ permMarginal C a b := permMarginal_nonneg hnn hpos a b
    have hnn_r : 0 ≤ C a b * Real.sqrt (permOffDiagProb C a) / (1 + C a b) := by positivity
    nlinarith
  · have hub := perm_union_bound hsymm hnn hdiag hpos hab
    have h1 : (1 + C a b ^ 2) * ((deletePairReal C hab).permanent / C.permanent) ≤
        (1 + C a b ^ 2) / (1 + C a b) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hdelta (by positivity : (0 : ℝ) ≤ 1 + C a b ^ 2)
      rw [mul_one_div] at hmul
      exact hmul
    have halg : 1 - (1 + C a b ^ 2) / (1 + C a b) ^ 2 = 2 * C a b / (1 + C a b) ^ 2 := by
      field_simp [show (1 + C a b : ℝ) ≠ 0 by linarith]; ring
    linarith

/-- **Zhang Lemma 1.3 Step 2:** For all `a` with `r_a ≤ 2`, `m_a ≤ r_a^2 / (1 + r_a^2)`. -/
lemma zhang_lemma13_step2 {m : ℕ} (_hm : 1 ≤ m) {C : Matrix (Fin m) (Fin m) ℝ}
    (hnn : ∀ a b, 0 ≤ C a b) (hpos : 0 < C.permanent)
    (hma_mem : ∀ a, 0 < permOffDiagProb C a ∧ permOffDiagProb C a < 1)
    {r : Fin m → ℝ} (hr_pos : ∀ a, 0 < r a)
    (hbal : ∀ a, r a * uOfR (r a) = ∑ b ∈ Finset.univ.erase a, C a b * uOfR (r b))
    (h22 : ∀ a b, a ≠ b → permMarginal C a b ^ 2 ≤
      C a b ^ 2 * min (permOffDiagProb C a * (1 - permOffDiagProb C b))
                      (permOffDiagProb C b * (1 - permOffDiagProb C a))) :
    ∀ a : Fin m, r a ≤ 2 → permOffDiagProb C a ≤ (r a) ^ 2 / (1 + (r a) ^ 2) := by
  by_contra hfail
  push Not at hfail
  rcases hfail with ⟨a₀, ha₀_le2, ha₀_gt⟩
  let S : Finset (Fin m) := Finset.univ.filter (fun a => r a ≤ 2)
  have hS_ne : S.Nonempty := ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀_le2⟩⟩
  let score : Fin m → ℝ := fun a => Real.sqrt (permOffDiagProb C a * (1 + (r a) ^ 2)) / r a
  obtain ⟨i, hi_mem, hi_max⟩ := Finset.exists_max_image S score hS_ne
  have hi_le2 : r i ≤ 2 := (Finset.mem_filter.mp hi_mem).2
  have hi_gt : (r i) ^ 2 / (1 + (r i) ^ 2) < permOffDiagProb C i := by
    have hsc_a0 : 1 < score a₀ := by
      dsimp [score]
      rw [lt_div_iff₀ (hr_pos a₀), one_mul]
      rw [Real.lt_sqrt (le_of_lt (hr_pos a₀))]
      rw [div_lt_iff₀ (by positivity)] at ha₀_gt
      linarith
    have hsc_i : 1 < score i :=
      lt_of_lt_of_le hsc_a0 (hi_max a₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀_le2⟩))
    dsimp [score] at hsc_i
    rw [lt_div_iff₀ (hr_pos i), one_mul, Real.lt_sqrt (le_of_lt (hr_pos i))] at hsc_i
    rw [div_lt_iff₀ (by positivity)]
    linarith
  -- Show `p_{ij} ≤ C_{ij} √(m_i (1 - m_i)) * u_j / u_i` for every `j ≠ i`
  have hp_ub : ∀ j ∈ Finset.univ.erase i,
      permMarginal C i j ≤ C i j * Real.sqrt (permOffDiagProb C i * (1 - permOffDiagProb C i)) *
        (uOfR (r j) / uOfR (r i)) := by
    intro j hj_mem
    have hij : i ≠ j := (Finset.mem_erase.mp hj_mem).1.symm
    have h22_ij := h22 i j hij
    have hmi0 : 0 < permOffDiagProb C i := (hma_mem i).1
    have hmi1 : 0 < 1 - permOffDiagProb C i := by linarith [(hma_mem i).2]
    have hmj0 : 0 < permOffDiagProb C j := (hma_mem j).1
    have hmj1 : 0 < 1 - permOffDiagProb C j := by linarith [(hma_mem j).2]
    by_cases hle : r j ≤ r i
    · have hj_le2 : r j ≤ 2 := le_trans hle hi_le2
      have hsc_le : score j ≤ score i := hi_max j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hj_le2⟩)
      have hmono := zhang_lemmaA1_mono.monotoneOn
        (show r j ∈ Ioc 0 2 from ⟨hr_pos j, hj_le2⟩) (show r i ∈ Ioc 0 2 from ⟨hr_pos i,
          hi_le2⟩) hle
      -- Combine `√(m_j / m_i) ≤ (r_j √(1 + r_i^2)) / (r_i √(1 + r_j^2)) ≤ u_j / u_i`
      have hratio : Real.sqrt (permOffDiagProb C j) / Real.sqrt (permOffDiagProb C i) ≤
          uOfR (r j) / uOfR (r i) := by
        have h1 : Real.sqrt (permOffDiagProb C j) / Real.sqrt (permOffDiagProb C i) ≤
            (r j * Real.sqrt (1 + (r i) ^ 2)) / (r i * Real.sqrt (1 + (r j) ^ 2)) := by
          dsimp [score] at hsc_le
          rw [Real.sqrt_mul (le_of_lt hmj0), Real.sqrt_mul (le_of_lt hmi0)] at hsc_le
          have hs1 : 0 < Real.sqrt (1 + (r j) ^ 2) := Real.sqrt_pos.mpr (by positivity)
          have hs2 : 0 < Real.sqrt (1 + (r i) ^ 2) := Real.sqrt_pos.mpr (by positivity)
          have hsmi : 0 < Real.sqrt (permOffDiagProb C i) := Real.sqrt_pos.mpr hmi0
          rw [div_le_div_iff₀ (hr_pos j) (hr_pos i)] at hsc_le
          rw [div_le_div_iff₀ hsmi (mul_pos (hr_pos i) hs1)]
          nlinarith
        have h2 : (r j * Real.sqrt (1 + (r i) ^ 2)) / (r i * Real.sqrt (1 + (r j) ^ 2)) ≤
            uOfR (r j) / uOfR (r i) := by
          have hs1 : 0 < Real.sqrt (1 + (r j) ^ 2) := Real.sqrt_pos.mpr (by positivity)
          have hs2 : 0 < Real.sqrt (1 + (r i) ^ 2) := Real.sqrt_pos.mpr (by positivity)
          have hu1 : 0 < uOfR (r j) := uOfR_pos (hr_pos j)
          have hu2 : 0 < uOfR (r i) := uOfR_pos (hr_pos i)
          rw [div_le_div_iff₀ (mul_pos hu1 hs1) (mul_pos hu2 hs2)] at hmono
          rw [div_le_div_iff₀ (mul_pos (hr_pos i) hs1) hu2]
          nlinarith
        exact le_trans h1 h2
      have hp_le1 : permMarginal C i j ≤ C i j * Real.sqrt (permOffDiagProb C j * (1 -
        permOffDiagProb C i)) := by
        have hsq : permMarginal C i j ^ 2 ≤ (C i j * Real.sqrt (permOffDiagProb C j * (1 -
          permOffDiagProb C i))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (mul_nonneg (le_of_lt hmj0) (le_of_lt hmi1))]
          exact le_trans h22_ij (mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _))
        have hnn_l := permMarginal_nonneg hnn hpos i j
        have hnn_r : 0 ≤ C i j * Real.sqrt (permOffDiagProb C j * (1 - permOffDiagProb C i)) := by
          exact mul_nonneg (hnn i j) (Real.sqrt_nonneg _)
        nlinarith
      have hsqrt_le : Real.sqrt (permOffDiagProb C j * (1 - permOffDiagProb C i)) ≤
          Real.sqrt (permOffDiagProb C i * (1 - permOffDiagProb C i)) * (uOfR (r j) / uOfR (r i)) :=
            by
        rw [Real.sqrt_mul (le_of_lt hmj0), Real.sqrt_mul (le_of_lt hmi0)]
        have hsmi : 0 < Real.sqrt (permOffDiagProb C i) := Real.sqrt_pos.mpr hmi0
        rw [div_le_iff₀ hsmi] at hratio
        have h1 : Real.sqrt (permOffDiagProb C j) * Real.sqrt (1 - permOffDiagProb C i) ≤
            (uOfR (r j) / uOfR (r i) * Real.sqrt (permOffDiagProb C i)) * Real.sqrt (1 -
              permOffDiagProb C i) :=
          mul_le_mul_of_nonneg_right hratio (Real.sqrt_nonneg _)
        linarith
      calc permMarginal C i j
          ≤ C i j * Real.sqrt (permOffDiagProb C j * (1 - permOffDiagProb C i)) := hp_le1
        _ ≤ C i j * (Real.sqrt (permOffDiagProb C i * (1 - permOffDiagProb C i)) *
          (uOfR (r j) / uOfR (r i))) :=
            mul_le_mul_of_nonneg_left hsqrt_le (hnn i j)
        _ = _ := by ring
    · push Not at hle
      have hu_ge : 1 ≤ uOfR (r j) / uOfR (r i) := by
        rw [one_le_div (uOfR_pos (hr_pos i))]
        exact le_of_lt (uOfR_strictMonoOn (le_of_lt (hr_pos i)) (le_of_lt (hr_pos j)) hle)
      have hmin_le : min (permOffDiagProb C i * (1 - permOffDiagProb C j))
          (permOffDiagProb C j * (1 - permOffDiagProb C i)) ≤
          permOffDiagProb C i * (1 - permOffDiagProb C i) := by
        by_cases hmj : permOffDiagProb C i ≤ permOffDiagProb C j
        · exact le_trans (min_le_left _ _) (by nlinarith)
        · exact le_trans (min_le_right _ _) (by nlinarith)
      have hp_le1 : permMarginal C i j ≤ C i j * Real.sqrt (permOffDiagProb C i * (1 -
        permOffDiagProb C i)) := by
        have hsq : permMarginal C i j ^ 2 ≤ (C i j * Real.sqrt (permOffDiagProb C i * (1 -
          permOffDiagProb C i))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (mul_nonneg (le_of_lt hmi0) (le_of_lt hmi1))]
          exact le_trans h22_ij (mul_le_mul_of_nonneg_left hmin_le (sq_nonneg _))
        have hnn_l := permMarginal_nonneg hnn hpos i j
        have hnn_r : 0 ≤ C i j * Real.sqrt (permOffDiagProb C i * (1 - permOffDiagProb C i)) :=
          mul_nonneg (hnn i j) (Real.sqrt_nonneg _)
        nlinarith
      have hnn_f : 0 ≤ C i j * Real.sqrt (permOffDiagProb C i * (1 - permOffDiagProb C i)) :=
        mul_nonneg (hnn i j) (Real.sqrt_nonneg _)
      calc permMarginal C i j
          ≤ C i j * Real.sqrt (permOffDiagProb C i * (1 - permOffDiagProb C i)) * 1 := by linarith
        _ ≤ C i j * Real.sqrt (permOffDiagProb C i * (1 - permOffDiagProb C i)) *
          (uOfR (r j) / uOfR (r i)) :=
            mul_le_mul_of_nonneg_left hu_ge hnn_f
  -- Sum over `j ≠ i`
  have hsum : permOffDiagProb C i ≤ r i * Real.sqrt (permOffDiagProb C i * (1 -
    permOffDiagProb C i)) := by
    conv_lhs => rw [permOffDiagProb_eq_sum hpos i]
    calc ∑ j ∈ Finset.univ.erase i, permMarginal C i j
        ≤ ∑ j ∈ Finset.univ.erase i,
            C i j * Real.sqrt (permOffDiagProb C i * (1 - permOffDiagProb C i)) *
              (uOfR (r j) / uOfR (r i)) := Finset.sum_le_sum hp_ub
      _ = (Real.sqrt (permOffDiagProb C i * (1 - permOffDiagProb C i)) / uOfR (r i)) *
            ∑ j ∈ Finset.univ.erase i, C i j * uOfR (r j) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = (Real.sqrt (permOffDiagProb C i * (1 - permOffDiagProb C i)) / uOfR (r i)) *
            (r i * uOfR (r i)) := by rw [← hbal i]
      _ = r i * Real.sqrt (permOffDiagProb C i * (1 - permOffDiagProb C i)) := by
          field_simp [(uOfR_pos (hr_pos i)).ne']
  have hmi0 : 0 < permOffDiagProb C i := (hma_mem i).1
  have hmi1 : 0 < 1 - permOffDiagProb C i := by linarith [(hma_mem i).2]
  have hsq : permOffDiagProb C i ^ 2 ≤ (r i) ^ 2 * (permOffDiagProb C i * (1 -
    permOffDiagProb C i)) := by
    have h1 : permOffDiagProb C i ^ 2 ≤ (r i * Real.sqrt (permOffDiagProb C i * (1 -
      permOffDiagProb C i))) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hmi0) hsum 2
    rwa [mul_pow, Real.sq_sqrt (mul_nonneg (le_of_lt hmi0) (le_of_lt hmi1))] at h1
  have hle_final : permOffDiagProb C i ≤ (r i) ^ 2 / (1 + (r i) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  linarith

/-- Pure algebraic core of the non-strict Step 3 adaptation (`11/16 > 2/3` at `w = 1/2`). -/
private lemma critic_step3_alg_core {w s c mj : ℝ} (hw0 : 0 < w) (hw12 : w ≤ 1 / 2)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hwc : w ≤ c / (1 + c))
    (hdiff_nn : 0 ≤ s - w) (hdiff_lt : s - w < w / 2)
    (h24 : 2 * c / (1 + c) ^ 2 ≤ s ^ 2 + mj - 2 * (w * s)) :
    (4 / 3 : ℝ) * w < mj := by
  set t := c / (1 + c)
  have ht_half : t ≤ 1 / 2 := by
    dsimp [t]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have ht_eq : c / (1 + c) ^ 2 = t * (1 - t) := by
    dsimp [t]; field_simp [show (1 + c : ℝ) ≠ 0 by linarith]; ring
  have htc : w * (1 - w) ≤ c / (1 + c) ^ 2 := by
    rw [ht_eq]
    have h1 : t * (1 - t) - w * (1 - w) = (t - w) * (1 - t - w) := by ring
    have h2 : 0 ≤ t - w := by linarith
    have h3 : 0 ≤ 1 - t - w := by linarith
    have h4 : 0 ≤ (t - w) * (1 - t - w) := mul_nonneg h2 h3
    linarith
  have hid : 2 * (w * (1 - w)) + 2 * (w * s) - s ^ 2 = 2 * w - w ^ 2 - (s - w) ^ 2 := by ring
  have hsq_lt : (s - w) ^ 2 < (w / 2) ^ 2 := pow_lt_pow_left₀ hdiff_lt hdiff_nn (by norm_num)
  have h54 : (4 / 3 : ℝ) * w < 2 * w - (5 / 4 : ℝ) * w ^ 2 := by
    have hfac : 2 * w - (5 / 4 : ℝ) * w ^ 2 - (4 / 3 : ℝ) * w = w * (2 / 3 - (5 / 4 : ℝ) * w) := by
      ring
    have hpos : 0 < w * (2 / 3 - (5 / 4 : ℝ) * w) := mul_pos hw0 (by linarith)
    linarith
  have h2tc : 2 * (w * (1 - w)) ≤ 2 * c / (1 + c) ^ 2 := by
    have hrew : 2 * c / (1 + c) ^ 2 = 2 * (c / (1 + c) ^ 2) := by ring
    linarith
  have hsq_exp : (w / 2) ^ 2 = w ^ 2 / 4 := by ring
  linarith

private lemma critic_step3_upper_mj {ri rj cij ui uj mj w : ℝ}
    (hri0 : 0 < ri) (hrj0 : 0 < rj) (hri_lam : ri < 21 / 20)
    (hc_gt : ri / (21 / 20) < cij) (hgt : ri / (ri + 21 / 20) < w)
    (hbal_term : cij * uj ≤ ri * ui) (hui_eq : ui = uOfR ri) (huj_eq : uj = uOfR rj)
    (hmj_le : rj ≤ 2 → mj ≤ rj ^ 2 / (1 + rj ^ 2)) :
    mj < (4 / 3 : ℝ) * w := by
  have hlam : (0 : ℝ) < 21 / 20 := by norm_num
  have hc_pos : 0 < cij := lt_trans (div_pos hri0 hlam) hc_gt
  have h1 : uj ≤ ri / cij * ui := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc_pos]; linarith
  have h2 : ri / cij < 21 / 20 := by
    rw [div_lt_iff₀ hc_pos]
    rw [div_lt_iff₀ hlam] at hc_gt
    linarith
  have hui_pos : 0 < ui := hui_eq ▸ uOfR_pos hri0
  have h3 : ri / cij * ui < (21 / 20 : ℝ) * ui := mul_lt_mul_of_pos_right h2 hui_pos
  have hu_j_lt : uOfR rj < uOfR (4 * ri / 3) := by
    rw [← huj_eq]; exact lt_trans (lt_of_le_of_lt h1 h3) (hui_eq ▸ (zhang_lemmaA1_bounds hri0
      hri_lam).1)
  have hrj_lt : rj < 4 * ri / 3 := by
    by_contra hge; push Not at hge
    have :=
      uOfR_strictMonoOn.monotoneOn (mem_Ici.mpr (by linarith)) (mem_Ici.mpr (le_of_lt hrj0)) hge
    linarith
  have hle := hmj_le (by linarith)
  have hsq_lt : rj ^ 2 / (1 + rj ^ 2) < (4 * ri / 3) ^ 2 / (1 + (4 * ri / 3) ^ 2) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hsq : rj ^ 2 < (4 * ri / 3) ^ 2 := pow_lt_pow_left₀ hrj_lt (le_of_lt hrj0) (by norm_num)
    linarith
  have hrew : (4 * ri / 3) ^ 2 / (1 + (4 * ri / 3) ^ 2) = 16 * ri ^ 2 / (9 + 16 * ri ^ 2) := by
    field_simp [show (1 + (4 * ri / 3) ^ 2 : ℝ) ≠ 0 by positivity,
      show (9 + 16 * ri ^ 2 : ℝ) ≠ 0 by positivity]; ring
  have hbd := (zhang_lemmaA1_bounds hri0 hri_lam).2
  linarith

/-- **Verified Non-Strict Equality-Clause Adaptation for Zhang Lemma 1.3 Step 3:**
    Even when `δ ≤ 1 / (1 + C_{ab})^2` is **non-strict** (which occurs on tight boundary cases
    like `A_{ab} = c * I_2` in an equality case `per(A) = per(G)`), propagating non-strict
    Eqs. (2.3)–(2.4) through Zhang Lemma 1.3 Step 3 STILL proves non-strict Eq. (1.14):
      `p_{ij} ≤ √m_i * min (1/2) (r_i / (r_i + 21/20))`,
    because `2 w - (5/4) w^2 ≥ (11/8) w > (4/3) w` holds STRICTLY even at `w = 1/2`
    (`11/16 > 2/3`)! -/
theorem critic_lemma13_step3_nonstrict {m : ℕ} {C : Matrix (Fin m) (Fin m) ℝ}
    (hnn : ∀ a b, 0 ≤ C a b) (hle1 : ∀ a b, C a b ≤ 1) (hpos : 0 < C.permanent)
    (hma_mem : ∀ a, 0 < permOffDiagProb C a ∧ permOffDiagProb C a < 1)
    {r : Fin m → ℝ} (hr_pos : ∀ a, 0 < r a)
    (hbal : ∀ a, r a * uOfR (r a) = ∑ b ∈ Finset.univ.erase a, C a b * uOfR (r b))
    (hstep2 : ∀ a, r a ≤ 2 → permOffDiagProb C a ≤ (r a) ^ 2 / (1 + (r a) ^ 2))
    (h23 : ∀ a b, a ≠ b → permMarginal C a b ≤ C a b * Real.sqrt (permOffDiagProb C a) / (1 +
      C a b))
    (h24 : ∀ a b, a ≠ b → 2 * C a b / (1 + C a b) ^ 2 ≤
      permOffDiagProb C a + permOffDiagProb C b - 2 * permMarginal C a b) :
    ∀ i j : Fin m, i ≠ j →
      permMarginal C i j ≤
        Real.sqrt (permOffDiagProb C i) * min (1 / 2) (r i / (r i + 21 / 20)) := by
  intro i j hij
  have hmi0 : 0 < permOffDiagProb C i := (hma_mem i).1
  have hsmi : 0 < Real.sqrt (permOffDiagProb C i) := Real.sqrt_pos.mpr hmi0
  set w : ℝ := permMarginal C i j / Real.sqrt (permOffDiagProb C i)
  have hw_eq : permMarginal C i j = w * Real.sqrt (permOffDiagProb C i) :=
    (div_mul_cancel₀ _ hsmi.ne').symm
  have hw_nn : 0 ≤ w := div_nonneg (permMarginal_nonneg hnn hpos i j) (le_of_lt hsmi)
  -- Non-strict Eq. (2.15): `w ≤ c / (1 + c) ≤ 1/2`
  have hw_le_c : w ≤ C i j / (1 + C i j) := by
    dsimp [w]
    rw [div_le_iff₀ hsmi]
    have := h23 i j hij
    linarith [show C i j * Real.sqrt (permOffDiagProb C i) / (1 + C i j) =
      C i j / (1 + C i j) * Real.sqrt (permOffDiagProb C i) by ring]
  have hc_le_half : C i j / (1 + C i j) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith [hnn i j]) (by norm_num)]
    linarith [hle1 i j]
  have hw_le_half : w ≤ 1 / 2 := le_trans hw_le_c hc_le_half
  -- Prove non-strict `w ≤ r_i / (r_i + 21/20)` by contradiction (`w > r_i / (r_i + 21/20)`)
  have hw_le_rlam : w ≤ r i / (r i + 21 / 20) := by
    by_contra hgt; push Not at hgt
    have hri_pos : 0 < r i := hr_pos i
    have hlam : (0 : ℝ) < 21 / 20 := by norm_num
    -- Strict `r_i / (r_i + λ) < w ≤ c / (1 + c) ≤ 1/2` forces STRICT `r_i < λ` and STRICT `c > r_i
    -- / λ`
    have hri_lt_lam : r i < 21 / 20 := by
      have h1 : r i / (r i + 21 / 20) < 1 / 2 := lt_of_lt_of_le hgt hw_le_half
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)] at h1
      linarith
    have hc_gt : r i / (21 / 20) < C i j := by
      have h1 : r i / (r i + 21 / 20) < C i j / (1 + C i j) := lt_of_lt_of_le hgt hw_le_c
      rw [div_lt_div_iff₀ (by linarith) (by linarith [hnn i j])] at h1
      rw [div_lt_iff₀ hlam]
      nlinarith
    have hw_pos : 0 < w := lt_trans (div_pos hri_pos (by linarith)) hgt
    -- Step 2 gives `m_i ≤ r_i^2 / (1 + r_i^2)`, hence STRICT `w / √m_i > 2/3` and STRICT `√m_i - w
    -- < w/2`
    have hmi_le := hstep2 i (by linarith)
    have hcs_lam : (20 / 29 : ℝ) ≤ Real.sqrt (1 + (r i) ^ 2) / (r i + 21 / 20) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      have hsq : (20 * (r i + 21 / 20)) ^ 2 ≤ (29 * Real.sqrt (1 + (r i) ^ 2)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
        have : (29 : ℝ) ^ 2 * (1 + (r i) ^ 2) - (20 * (r i + 21 / 20)) ^ 2 =
            (21 * r i - 20) ^ 2 := by ring
        nlinarith [sq_nonneg (21 * r i - 20)]
      nlinarith [Real.sqrt_nonneg (1 + (r i) ^ 2)]
    have hw_div_s : 2 / 3 < w / Real.sqrt (permOffDiagProb C i) := by
      have h1 : r i / Real.sqrt (1 + (r i) ^ 2) ≥ Real.sqrt (permOffDiagProb C i) := by
        rw [ge_iff_le, Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        rw [div_pow, Real.sq_sqrt (by positivity)]
        exact hmi_le
      have h2 : Real.sqrt (1 + (r i) ^ 2) / (r i + 21 / 20) < w / Real.sqrt (permOffDiagProb C i) :=
        by
        rw [div_lt_div_iff₀ (by linarith) hsmi]
        have hmul := mul_lt_mul_of_pos_right hgt (Real.sqrt_pos.mpr (by positivity : 0 < 1 +
          (r i) ^ 2))
        have h3 : Real.sqrt (permOffDiagProb C i) * Real.sqrt (1 + (r i) ^ 2) ≤ r i := by
          have := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg (1 + (r i) ^ 2))
          rwa [div_mul_cancel₀ _ (Real.sqrt_pos.mpr (by positivity : 0 < 1 +
            (r i) ^ 2)).ne'] at this
        have h4 : r i / (r i + 21 / 20) * (r i + 21 / 20) = r i := div_mul_cancel₀ _ (by linarith)
        have h5 : r i < w * (r i + 21 / 20) := by
          rw [div_lt_iff₀ (by linarith)] at hgt; exact hgt
        nlinarith
      linarith
    have hdiff_lt : Real.sqrt (permOffDiagProb C i) - w < w / 2 := by
      rw [lt_div_iff₀ hsmi] at hw_div_s
      linarith
    have hdiff_nn : 0 ≤ Real.sqrt (permOffDiagProb C i) - w := by
      have hp_le := permMarginal_le_offDiag hnn hpos hij
      rw [hw_eq] at hp_le
      have hsq : permOffDiagProb C i = Real.sqrt (permOffDiagProb C i) *
        Real.sqrt (permOffDiagProb C i) :=
        (Real.mul_self_sqrt (le_of_lt hmi0)).symm
      have hp_le' : w * Real.sqrt (permOffDiagProb C i) ≤
          Real.sqrt (permOffDiagProb C i) * Real.sqrt (permOffDiagProb C i) := hsq ▸ hp_le
      nlinarith
    -- From non-strict Eq. (2.4) + `t ↦ t(1 - t)` increasing on `[0, 1/2]`:
    -- `m_j ≥ 2w - w^2 - (√m_i - w)^2 > 2w - (5/4) w^2 ≥ (11/8) w > (4/3) w` (STRICT even at `w =
    -- 1/2`!)
    have hmj_gt : (4 / 3 : ℝ) * w < permOffDiagProb C j := by
      have hmi_sq : permOffDiagProb C i = Real.sqrt (permOffDiagProb C i) ^ 2 :=
        (Real.sq_sqrt (le_of_lt hmi0)).symm
      have h24_ij : 2 * C i j / (1 + C i j) ^ 2 ≤
          Real.sqrt (permOffDiagProb C i) ^ 2 + permOffDiagProb C j - 2 * (w *
            Real.sqrt (permOffDiagProb C i)) := by
        have h := h24 i j hij
        rw [hw_eq] at h
        linarith
      exact critic_step3_alg_core hw_pos hw_le_half (hnn i j) (hle1 i j) hw_le_c hdiff_nn hdiff_lt
        h24_ij
    -- Upper bound on `m_j`: `u_j ≤ (r_i / c) u_i < (21/20) u(r_i) < u(4 r_i / 3)` ⇒ `r_j < 4 r_i /
    -- 3 < 2`
    have hbal_term : C i j * uOfR (r j) ≤ r i * uOfR (r i) := by
      rw [hbal i]
      exact Finset.single_le_sum (fun b _ => mul_nonneg (hnn i b) (le_of_lt (uOfR_pos (hr_pos b))))
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
    have hmj_lt : permOffDiagProb C j < (4 / 3 : ℝ) * w :=
      critic_step3_upper_mj hri_pos (hr_pos j) hri_lt_lam hc_gt hgt hbal_term rfl rfl (hstep2 j)
    linarith
  rw [hw_eq, mul_comm]
  exact mul_le_mul_of_nonneg_left (le_min hw_le_half hw_le_rlam) (le_of_lt hsmi)

/-- Helper for `theoremC_normalized_strong_induction`: refutes `A.permanent.re ≤ C.permanent`
    in the non-isolated `n + 2` block case via the non-strict boundary adaptation. -/
private theorem theoremC_normalized_no_iso
    (hLieb : LiebPermanentInequality)
    (hGauss : GaussianSubharmonicBound)
    (hWick : ZhangWickMarginalBound)
    (hL15 : ZhangLemma15EntropyStrict)
    {n : ℕ} {A : Matrix (Fin ((n + 2) * 2)) (Fin ((n + 2) * 2)) ℂ}
    (hA : A.PosSemidef) (hdiag : ∀ a : Fin (n + 2), blockMatrix A a a = 1)
    (hG_nn : ∀ a b : Fin (n + 2),
      (blockPermanentMatrix A a b).im = 0 ∧ 0 ≤ (blockPermanentMatrix A a b).re)
    (ih : ∀ m < n + 2, ∀ {B : Matrix (Fin (m * 2)) (Fin (m * 2)) ℂ},
      B.PosSemidef → (∀ a : Fin m, blockMatrix B a a = 1) →
      (∀ a b : Fin m, (blockPermanentMatrix B a b).im = 0 ∧ 0 ≤ (blockPermanentMatrix B a b).re) →
      (blockPermanentMatrix B).permanent.re ≤ B.permanent.re ∧
      ((∃ a b : Fin m, a ≠ b ∧ (blockPermanentMatrix B a b).re ≠ 0) →
        (blockPermanentMatrix B).permanent.re < B.permanent.re))
    {C : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ}
    (hC_eq_mod : C = modulusBlockPermMatrix A)
    (hC_map : C.map Complex.ofReal = blockPermanentMatrix A)
    (hC_perm : C.permanent = (blockPermanentMatrix A).permanent.re)
    (hC_symm : ∀ a b, C a b = C b a)
    (hC_nn : ∀ a b, 0 ≤ C a b)
    (hC_diag : ∀ a, C a a = 1)
    (hC_le1 : ∀ a b, C a b ≤ 1)
    (hiso : ∀ a₀ : Fin (n + 2), 0 < ∑ b ∈ Finset.univ.erase a₀, C a₀ b) :
    (blockPermanentMatrix A).permanent.re < A.permanent.re := by
  by_contra hnotlt; push Not at hnotlt
  have hunit : ∀ i : Fin ((n + 2) * 2), A i i = 1 := by
    intro i
    let p := finProdFinEquiv.symm i
    have h1 := congrFun (congrFun (hdiag p.1) p.2) p.2
    simp only [blockMatrix, Matrix.one_apply_eq] at h1
    rwa [show (p.1, p.2) = p from Prod.mk.eta, Equiv.apply_symm_apply] at h1
  have hA_ge1 : 1 ≤ A.permanent.re := lieb_unit_diag_ge_one hLieb A hA hunit
  have hA_pos : 0 < A.permanent.re := by linarith
  have hC_pos : 0 < C.permanent := by rw [hC_perm]; linarith
  -- IH at `n < n + 2` + `lieb_two_blocks_k2` gives NON-STRICT `δ ≤ (1 + C_{ab})^{-2}`
  have hdelta_le : ∀ {a b : Fin (n + 2)} (hab : a ≠ b),
      (deletePairReal C hab).permanent / C.permanent ≤ 1 / (1 + C a b) ^ 2 := by
    intro a b hab
    have hdel_psd := deleteTwoBlocks_posSemidef hA hab
    let T : Finset (Fin (n + 2)) := (Finset.univ.erase a).erase b
    have hT : T.card = n := by simpa [T] using card_erase_erase_eq hab
    let eT : Fin n ≃ T := (T.equivFinOfCardEq hT).symm
    have hdel_blk : ∀ x y : Fin n,
        blockMatrix (deleteTwoBlocks A hab) x y = blockMatrix A (eT x).val (eT y).val := by
      intro x y; ext u v
      simp only [blockMatrix, deleteTwoBlocks, Matrix.submatrix_apply,
        Equiv.symm_apply_apply, T, eT]
    have hdel_diag : ∀ x : Fin n, blockMatrix (deleteTwoBlocks A hab) x x = 1 := fun x => by
      rw [hdel_blk]; exact hdiag (eT x).val
    have hdel_nn : ∀ x y : Fin n,
        (blockPermanentMatrix (deleteTwoBlocks A hab) x y).im = 0 ∧
        0 ≤ (blockPermanentMatrix (deleteTwoBlocks A hab) x y).re := fun x y => by
      simpa [blockPermanentMatrix, hdel_blk] using hG_nn (eT x).val (eT y).val
    have hih_n := (ih n (by omega) hdel_psd hdel_diag hdel_nn).1
    have hdel_perm : (deletePairReal C hab).permanent =
        (blockPermanentMatrix (deleteTwoBlocks A hab)).permanent.re := by
      have h1 : (blockPermanentMatrix (deleteTwoBlocks A hab)).permanent =
          ((deletePairReal C hab).permanent : ℂ) := by
        have hmat : blockPermanentMatrix (deleteTwoBlocks A hab) =
            (deletePairReal C hab).map Complex.ofReal := by
          ext x y
          simp only [blockPermanentMatrix, hdel_blk, Matrix.map_apply, deletePairReal,
            Matrix.submatrix_apply, T, eT]
          have hC_re : C (eT x).val (eT y).val =
              (blockPermanentMatrix A (eT x).val (eT y).val).re := by
            have hm := congrFun (congrFun hC_map (eT x).val) (eT y).val
            simpa [Matrix.map_apply] using congrArg Complex.re hm
          rw [hC_re]
          exact Complex.ext rfl (by simpa [blockPermanentMatrix] using (hG_nn _ _).1)
        rw [hmat]; unfold Matrix.permanent
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun σ _ => by rw [Complex.ofReal_prod]; rfl
      rw [h1, Complex.ofReal_re]
    have hlieb2 := lieb_two_blocks_k2 hLieb hA hdiag hab
    have hCab_eq : ‖(blockMatrix A a b).permanent‖ = C a b := by
      have h := congrFun (congrFun hC_eq_mod a) b
      exact h.symm
    rw [hCab_eq] at hlieb2
    have h1c_pos : 0 < (1 + C a b) ^ 2 := sq_pos_of_pos (by linarith [hC_nn a b])
    rw [div_le_div_iff₀ hC_pos h1c_pos, one_mul, hdel_perm]
    have h1 : (1 + C a b) ^ 2 *
        (blockPermanentMatrix (deleteTwoBlocks A hab)).permanent.re ≤
        (1 + C a b) ^ 2 * (deleteTwoBlocks A hab).permanent.re :=
      mul_le_mul_of_nonneg_left hih_n (sq_nonneg _)
    have h2 : A.permanent.re ≤ C.permanent := by rw [hC_perm]; exact hnotlt
    linarith
  obtain ⟨r, hr_pos, hbal⟩ := exists_balance_params (by omega : 1 ≤ n + 2) hC_nn hiso
  have hC_psd : (C.map Complex.ofReal).PosSemidef :=
    hC_map ▸ blockPermanentMatrix_posSemidef hA
  have hma_mem : ∀ a, 0 < permOffDiagProb C a ∧ permOffDiagProb C a < 1 :=
    permOffDiagProb_mem_Ioo hC_symm hC_nn hC_diag hiso
  have h22 : ∀ a b, a ≠ b → permMarginal C a b ^ 2 ≤
      C a b ^ 2 * min (permOffDiagProb C a * (1 - permOffDiagProb C b))
                      (permOffDiagProb C b * (1 - permOffDiagProb C a)) :=
    fun a b hab =>
      (zhang_lemma22_nonstrict hWick hC_psd hC_symm hC_nn hC_diag hC_pos hab (hdelta_le hab)).1
  have h23 : ∀ a b, a ≠ b → permMarginal C a b ≤ C a b *
      Real.sqrt (permOffDiagProb C a) / (1 + C a b) :=
    fun a b hab =>
      (zhang_lemma22_nonstrict hWick hC_psd hC_symm hC_nn hC_diag hC_pos hab (hdelta_le hab)).2.1
  have h24 : ∀ a b, a ≠ b → 2 * C a b / (1 + C a b) ^ 2 ≤
      permOffDiagProb C a + permOffDiagProb C b - 2 * permMarginal C a b :=
    fun a b hab =>
      (zhang_lemma22_nonstrict hWick hC_psd hC_symm hC_nn hC_diag hC_pos hab (hdelta_le hab)).2.2
  have hstep2 := zhang_lemma13_step2 (by omega : 1 ≤ n + 2) hC_nn hC_pos hma_mem hr_pos hbal h22
  have hstep3 :=
    critic_lemma13_step3_nonstrict hC_nn hC_le1 hC_pos hma_mem hr_pos hbal hstep2 h23 h24
  have hUB := hL15 (by omega : 1 ≤ n + 2) C hC_symm hC_nn hC_diag hma_mem r hr_pos hbal hstep2
    hstep3
  have hbal_mod : ∀ a, r a * uOfR (r a) =
      ∑ b ∈ Finset.univ.erase a, modulusBlockPermMatrix A a b * uOfR (r b) := by
    rw [← hC_eq_mod]; exact hbal
  have hLB := block_gaussian_lower_bound hGauss (k := 2) (by omega) hA hdiag hA_pos hr_pos hbal_mod
  have hLB_g : ∑ a : Fin (n + 2), gFn (r a) ≤ Real.log A.permanent.re := by
    convert hLB using 1
    refine Finset.sum_congr rfl fun a _ => ?_
    have hg2 : gammaStar 2 = 1 := rfl
    rw [hg2, one_mul, ← xOfR_eq_u_add_ru (le_of_lt (hr_pos a))]
    simpa using (two_mul_h_eq_g (hr_pos a)).symm
  have hlog_lt : Real.log C.permanent < Real.log A.permanent.re :=
    lt_of_lt_of_le hUB hLB_g
  have hlt_perm : C.permanent < A.permanent.re :=
    (Real.log_lt_log_iff hC_pos hA_pos).mp hlog_lt
  rw [hC_perm] at hlt_perm
  linarith

/-- **Unified Strong Induction for Theorem C (Proves BOTH `per(G) ≤ per(A)` AND Strict
    `per(G) < per(A)` Whenever `G ≠ I_m`, Using the Non-Strict Equality Adaptation):** -/
theorem theoremC_normalized_strong_induction
    (hLieb : LiebPermanentInequality)
    (hGauss : GaussianSubharmonicBound)
    (hWick : ZhangWickMarginalBound)
    (hL15 : ZhangLemma15EntropyStrict) :
    ∀ (m : ℕ) {A : Matrix (Fin (m * 2)) (Fin (m * 2)) ℂ},
      A.PosSemidef → (∀ a : Fin m, blockMatrix A a a = 1) →
      (∀ a b : Fin m, (blockPermanentMatrix A a b).im = 0 ∧ 0 ≤ (blockPermanentMatrix A a b).re) →
      (blockPermanentMatrix A).permanent.re ≤ A.permanent.re ∧
      ((∃ a b : Fin m, a ≠ b ∧ (blockPermanentMatrix A a b).re ≠ 0) →
        (blockPermanentMatrix A).permanent.re < A.permanent.re) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | n
    · intro A _ _ _
      refine ⟨?_, ?_⟩
      · have h1 : A.permanent = 1 := by unfold Matrix.permanent; simp
        have h2 : (blockPermanentMatrix A).permanent = 1 := by unfold Matrix.permanent; simp
        rw [h1, h2]
      · rintro ⟨a, -⟩; exact Fin.elim0 a
    · intro A hA hdiag _
      have hG1 : (blockPermanentMatrix A).permanent.re = 1 := by
        have hmat : blockPermanentMatrix A = 1 := by
          ext a b
          have ha : a = 0 := Fin.ext (by omega)
          have hb : b = 0 := Fin.ext (by omega)
          subst ha; subst hb
          simp [blockPermanentMatrix, hdiag 0, Matrix.permanent_one]
        rw [hmat, Matrix.permanent_one, Complex.one_re]
      have hunit : ∀ i : Fin (1 * 2), A i i = 1 := by
        intro i
        let p := finProdFinEquiv.symm i
        have h1 := congrFun (congrFun (hdiag p.1) p.2) p.2
        simp only [blockMatrix, Matrix.one_apply_eq] at h1
        rwa [show (p.1, p.2) = p from Prod.mk.eta, Equiv.apply_symm_apply] at h1
      refine ⟨?_, ?_⟩
      · rw [hG1]; exact lieb_unit_diag_ge_one hLieb A hA hunit
      · rintro ⟨a, b, hab, -⟩; exact (hab (Fin.ext (by omega))).elim
    · intro A hA hdiag hG_nn
      let C : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ := fun a b => (blockPermanentMatrix A a b).re
      have hC_eq_mod : C = modulusBlockPermMatrix A := by
        ext a b
        have h := hG_nn a b
        have hEq : blockPermanentMatrix A a b = ((blockPermanentMatrix A a b).re : ℂ) :=
          Complex.ext rfl (by simp [h.1])
        change (blockPermanentMatrix A a b).re = ‖blockPermanentMatrix A a b‖
        rw [hEq, Complex.norm_real, Real.norm_of_nonneg h.2, Complex.ofReal_re]
      have hC_map : C.map Complex.ofReal = blockPermanentMatrix A := by
        ext a b
        change ((C a b : ℝ) : ℂ) = blockPermanentMatrix A a b
        exact Complex.ext rfl (by simp [(hG_nn a b).1])
      have hC_perm : C.permanent = (blockPermanentMatrix A).permanent.re := by
        have h1 : (blockPermanentMatrix A).permanent = (C.permanent : ℂ) := by
          rw [← hC_map]
          unfold Matrix.permanent
          rw [Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun σ _ => by rw [Complex.ofReal_prod]; rfl
        rw [h1, Complex.ofReal_re]
      have hC_symm : ∀ a b, C a b = C b a := by
        rw [hC_eq_mod]; exact modulusBlockPermMatrix_symm hA
      have hC_nn : ∀ a b, 0 ≤ C a b := fun a b => (hG_nn a b).2
      have hC_diag : ∀ a, C a a = 1 := by
        rw [hC_eq_mod]; exact modulusBlockPermMatrix_diag_one hdiag
      have hC_le1 : ∀ a b, C a b ≤ 1 := fun a b => by
        rw [hC_eq_mod]; exact norm_perm_le_one_of_isContraction
          (isContraction_of_posSemidef_diag_one hA hdiag a b)
      by_cases htriv : ¬ ∃ a b : Fin (n + 2), a ≠ b ∧ (blockPermanentMatrix A a b).re ≠ 0
      · have hoff0 : ∀ a b : Fin (n + 2), a ≠ b → C a b = 0 := by
          intro a b hab; by_contra hne; exact htriv ⟨a, b, hab, hne⟩
        have hC1 : C.permanent = 1 := by
          rw [permanent_eq_prod_diag hoff0]; simp [hC_diag]
        have hunit : ∀ i : Fin ((n + 2) * 2), A i i = 1 := by
          intro i
          let p := finProdFinEquiv.symm i
          have h1 := congrFun (congrFun (hdiag p.1) p.2) p.2
          simp only [blockMatrix, Matrix.one_apply_eq] at h1
          rwa [show (p.1, p.2) = p from Prod.mk.eta, Equiv.apply_symm_apply] at h1
        refine ⟨?_, fun h => (htriv h).elim⟩
        rw [← hC_perm, hC1]; exact lieb_unit_diag_ge_one hLieb A hA hunit
      · push Not at htriv
        have hstrict : (blockPermanentMatrix A).permanent.re < A.permanent.re := by
          by_cases hiso : ∃ a₀ : Fin (n + 2), ∑ b ∈ Finset.univ.erase a₀, C a₀ b ≤ 0
          · rcases hiso with ⟨a₀, ha₀⟩
            have hrow0 : ∀ b : Fin (n + 2), b ≠ a₀ → C a₀ b = 0 := fun b hba =>
              (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hC_nn a₀ x).mp
                (le_antisymm ha₀ (Finset.sum_nonneg fun x _ => hC_nn a₀ x)) b
                (Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩)
            have hC_del : C.permanent = (blockPermanentMatrix (deleteBlock A a₀)).permanent.re := by
              rw [perm_eq_delete_isolated (hC_diag a₀) hrow0]
              have h1 : (blockPermanentMatrix (deleteBlock A a₀)).permanent =
                  ((C.submatrix a₀.succAbove a₀.succAbove).permanent : ℂ) := by
                have hmat : blockPermanentMatrix (deleteBlock A a₀) =
                    (C.submatrix a₀.succAbove a₀.succAbove).map Complex.ofReal := by
                  ext x y
                  simp only [blockPermanentMatrix, blockMatrix_deleteBlock, Matrix.map_apply, C]
                  exact Complex.ext rfl (by simpa [blockPermanentMatrix] using (hG_nn _ _).1)
                rw [hmat]; unfold Matrix.permanent
                rw [Complex.ofReal_sum]
                refine Finset.sum_congr rfl fun σ _ => by rw [Complex.ofReal_prod]; rfl
              rw [h1, Complex.ofReal_re]
            have hdel_psd := deleteBlock_posSemidef hA a₀
            have hdel_diag : ∀ x : Fin (n + 1), blockMatrix (deleteBlock A a₀) x x = 1 := fun x =>
              by
              rw [blockMatrix_deleteBlock]; exact hdiag (a₀.succAbove x)
            have hdel_nn : ∀ x y : Fin (n + 1),
                (blockPermanentMatrix (deleteBlock A a₀) x y).im = 0 ∧
                0 ≤ (blockPermanentMatrix (deleteBlock A a₀) x y).re := fun x y => by
              simpa [blockPermanentMatrix,
                blockMatrix_deleteBlock] using hG_nn (a₀.succAbove x) (a₀.succAbove y)
            rcases htriv with ⟨a, b, hab, hne⟩
            have ha_ne : a ≠ a₀ := fun h => by subst h; exact hne (hrow0 b hab.symm)
            have hb_ne : b ≠ a₀ := fun h =>
              by subst h; exact hne ((hC_symm a b).trans (hrow0 a hab))
            obtain ⟨x, hx⟩ := Fin.exists_succAbove_eq ha_ne
            obtain ⟨y, hy⟩ := Fin.exists_succAbove_eq hb_ne
            have hxy : x ≠ y := fun h => hab (by rw [← hx, ← hy, h])
            have hne' : (blockPermanentMatrix (deleteBlock A a₀) x y).re ≠ 0 := by
              simpa [blockPermanentMatrix, blockMatrix_deleteBlock, hx, hy] using hne
            have hih := (ih (n + 1) (by omega) hdel_psd hdel_diag hdel_nn).2 ⟨x, y, hxy, hne'⟩
            have hlieb := lieb_deleteBlock_le hLieb hA hdiag a₀
            rw [← hC_perm, hC_del]
            exact lt_of_lt_of_le hih hlieb
          · push Not at hiso
            exact theoremC_normalized_no_iso hLieb hGauss hWick hL15 hA hdiag hG_nn ih
              hC_eq_mod hC_map hC_perm hC_symm hC_nn hC_diag hC_le1 hiso
        exact ⟨le_of_lt hstrict, fun _ => hstrict⟩

/-- **THEOREM C (All-Rank `k = 2`, Diagonal `A_{aa}`, Nonnegative Block Permanents `G_{ab} ≥ 0`):**
    Direct all-rank generalization of Chollet's Conjecture: for ALL `m ≥ 1` and ANY complex
    Hermitian PSD `A ∈ ℙ_{2m}` with diagonal `2 × 2` diagonal blocks `A_{aa}` and nonnegative
    block permanents `per(A_{ab}) ≥ 0`, we have `per(A) ≥ per(G) ≥ 0`. -/
theorem theoremC_k2_nonneg_blockperm
    (hLieb : LiebPermanentInequality)
    (hGauss : GaussianSubharmonicBound)
    (hWick : ZhangWickMarginalBound)
    (hL15 : ZhangLemma15EntropyStrict)
    {m : ℕ} (_hm : 1 ≤ m)
    {A : Matrix (Fin (m * 2)) (Fin (m * 2)) ℂ}
    (hA : A.PosSemidef) (hdiag : HasDiagonalBlocks A)
    (hG_nn : ∀ a b : Fin m, (blockPermanentMatrix A a b).im = 0 ∧ 0 ≤
      (blockPermanentMatrix A a b).re) :
    A.permanent.im = 0 ∧
    (blockPermanentMatrix A).permanent.im = 0 ∧
    0 ≤ (blockPermanentMatrix A).permanent.re ∧
    (blockPermanentMatrix A).permanent.re ≤ A.permanent.re := by
  have hA_real := posSemidef_perm_real_nonneg hA
  have hG_real := posSemidef_perm_real_nonneg (blockPermanentMatrix_posSemidef hA)
  refine ⟨hA_real.1, hG_real.1, hG_real.2, ?_⟩
  by_cases hpos : ∀ i : Fin (m * 2), 0 < (A i i).re
  · obtain ⟨hA'_psd, hA'_blocks, hscale_pos, hA'_re, -, hG'_re, -, hG'_nn⟩ :=
      diag_normalize_block_diag hA hdiag hpos
    have hle :=
      (theoremC_normalized_strong_induction hLieb hGauss hWick hL15 m hA'_psd hA'_blocks (hG'_nn
      hG_nn)).1
    rw [hG'_re, hA'_re] at hle
    exact le_of_mul_le_mul_left hle hscale_pos
  · push Not at hpos
    rcases hpos with ⟨i₀, hi₀⟩
    have h0 : (A i₀ i₀).re = 0 := le_antisymm hi₀ (posSemidef_diag_re_nonneg hA i₀)
    obtain ⟨hAp, -, hGp⟩ := zero_diag_reduction hA h0
    rw [hAp, hGp]

/-- **THEOREM C (Full Equality Clause — Including Verified Non-Strict Boundary Adaptation):**
    Under the hypotheses of Theorem C with positive definite diagonal blocks `A_{aa} ≻ 0`,
    `per(A) = per(G)` holds if and only if `A` is block-diagonal (`A = ⨁_a A_{aa}`). -/
theorem theoremC_equality_iff
    (hLieb : LiebPermanentInequality)
    (hGauss : GaussianSubharmonicBound)
    (hWick : ZhangWickMarginalBound)
    (hL15 : ZhangLemma15EntropyStrict)
    {m : ℕ} (_hm : 1 ≤ m)
    {A : Matrix (Fin (m * 2)) (Fin (m * 2)) ℂ}
    (hA : A.PosSemidef) (hdiag : HasDiagonalBlocks A) (hpd : HasPosDefDiagBlocks A)
    (hG_nn : ∀ a b : Fin m, (blockPermanentMatrix A a b).im = 0 ∧ 0 ≤
      (blockPermanentMatrix A a b).re) :
    A.permanent.re = (blockPermanentMatrix A).permanent.re ↔ IsBlockDiagonal A := by
  constructor
  · intro heq
    have hpos : ∀ i : Fin (m * 2), 0 < (A i i).re := posDef_diag_blocks_implies_diag_re_pos hpd
    obtain ⟨hA'_psd, hA'_blocks, hscale_pos, hA'_re, -, hG'_re, hbd_iff, hG'_nn⟩ :=
      diag_normalize_block_diag hA hdiag hpos
    rw [← hbd_iff]
    set d : Fin (m * 2) → ℝ := fun i => (Real.sqrt (A i i).re)⁻¹
    set A' : Matrix (Fin (m * 2)) (Fin (m * 2)) ℂ :=
      Matrix.of fun i j => (d i : ℂ) * A i j * (d j : ℂ)
    have hA'_eq_G' : A'.permanent.re = (blockPermanentMatrix A').permanent.re := by
      rw [hA'_re, hG'_re, heq]
    have hind :=
      theoremC_normalized_strong_induction hLieb hGauss hWick hL15 m hA'_psd hA'_blocks (hG'_nn
      hG_nn)
    have hoff_G0 : ∀ a b : Fin m, a ≠ b → (blockPermanentMatrix A' a b).re = 0 := by
      intro a b hab
      by_contra hne
      have hlt := hind.2 ⟨a, b, hab, hne⟩
      linarith
    have hG'_one : blockPermanentMatrix A' = 1 := by
      ext a b
      simp only [Matrix.one_apply]
      by_cases hab : a = b
      · subst hab; simp [blockPermanentMatrix, hA'_blocks a, Matrix.permanent_one]
      · rw [ite_eq_right hab]
        exact Complex.ext (hoff_G0 a b hab) ((hG'_nn hG_nn a b).1)
    have hA'_perm_one : A'.permanent.re = 1 := by
      rw [hA'_eq_G', hG'_one, Matrix.permanent_one, Complex.one_re]
    intro a b hab
    ext u v
    by_contra hne
    have hunit : ∀ i : Fin (m * 2), A' i i = 1 := by
      intro i
      let p := finProdFinEquiv.symm i
      have h1 := congr_fun (congr_fun (hA'_blocks p.1) p.2) p.2
      simp only [blockMatrix, Matrix.one_apply_eq] at h1
      rwa [show (p.1, p.2) = p from Prod.mk.eta, Equiv.apply_symm_apply] at h1
    have hij : finProdFinEquiv (a, u) ≠ finProdFinEquiv (b, v) := fun h =>
      hab (congrArg Prod.fst (finProdFinEquiv.injective h))
    have hgt1 := lieb_2x2_strict_of_offdiag_ne_zero hLieb hA'_psd hunit hij hne
    linarith
  · intro hbd
    rw [perm_eq_of_isBlockDiagonal_hasDiagonalBlocks (by omega) hdiag hbd]


end MarcusDiagonal




end

end Papers.marcus_diagonal_kge3
