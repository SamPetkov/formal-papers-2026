module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "An Independent Universal 0-1 Dual Collapse Proof and Unconditional Lean 4
Formalization of the Wide Partition Conjecture and Wide Latin Tableau Colorability for Four
Distinct Part Sizes",
Hexagon 2612.01997v1 (2026), https://hexagonmath.org/2612.01997v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/wide-partition-q4-lean/tree/e7c3c63b73c285a745910ef339e43a94694eda03
-/

public import Papers.wide_partition_q4.CertSoundness1

/-!
# Certificate Soundness Part 2: Exhaustiveness Over All 24 Hoffman Families and `H24Holds` Assembly

Parts 3-4 of `CertSoundness`: `checkBranchZip_sound` and `q4_certificates_imply_H24`.
-/

namespace Papers.wide_partition_q4

@[expose] public section

open Finset BigOperators

namespace WidePartitionQ4.Cert

open M4

/-! ### Part 3: Combined Branch Checker & Exhaustiveness Over All 24 Hoffman Families -/

theorem checkBranchZip_sound (d m : Fin 4 → ℚ) (hd : ∀ u, 0 < d u) (hm : ∀ t, 0 ≤ m t)
    (hrect : ∀ a b : ℚ, 0 ≤ a → 0 ≤ b →
      ∑ t : Fin 4, m t * rectG (∑ u : Fin 4, if t ≤ u then d u else 0) a b ≤ a * b) :
    ∀ (fs : List Form) (cs : List BranchCert),
      checkBranchZip rect32Form fs cs = true →
      ∀ f ∈ fs, 0 ≤ evalForm f d m := by
  intro fs
  induction fs with
  | nil => intro _ _ f hf; simp at hf
  | cons g rest ih =>
    intro cs hchk f hf
    cases cs with
    | nil => unfold checkBranchZip at hchk; simp at hchk
    | cons c cs' =>
      cases c with
      | t5 atoms =>
        unfold checkBranchZip at hchk
        split at hchk
        · rename_i ha
          rcases List.mem_cons.mp hf with rfl | hrest
          · exact checkAtoms_sound d m hd hm hrect f atoms ha
          · exact ih cs' hchk f hrest
        · simp at hchk
      | rect32 idx =>
        unfold checkBranchZip at hchk
        split at hchk
        · rename_i hr
          rcases List.mem_cons.mp hf with rfl | hrest
          · simp only [beq_iff_eq] at hr
            obtain ⟨isSq2, xi, yi, zi, ccs, _, hok⟩ := all_rect32_ok idx f hr
            exact checkRectBranch_sound d m hd hm hrect f isSq2 xi yi zi ccs hok
          · exact ih cs' hchk f hrest
        · simp at hchk

private lemma mem_leafC3_of_mem_cart3 {l1 l2 l3 : List Form} {extra f : Form}
    (hf : f ∈ cart3 l1 l2 l3 extra) :
    ∃ i < l1.length, f ∈ leafC3 l1 l2 l3 extra i := by
  unfold cart3 at hf
  rw [List.mem_flatMap] at hf
  rcases hf with ⟨a, ha, hbc⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  refine ⟨i, hi, ?_⟩
  unfold leafC3
  rw [List.getElem?_eq_getElem hi]
  exact hbc

private lemma mem_leafC4_of_mem_cart4 {l1 l2 l3 l4 : List Form} {m2 m3 : ℤ} {extra f : Form}
    (hf : f ∈ cart4 l1 l2 l3 l4 m2 m3 extra) :
    ∃ i < l1.length, ∃ j < l2.length, f ∈ leafC4 l1 l2 l3 l4 m2 m3 extra i j := by
  unfold cart4 at hf
  rw [List.mem_flatMap] at hf
  rcases hf with ⟨a, ha, hbcd⟩
  rw [List.mem_flatMap] at hbcd
  rcases hbcd with ⟨b, hb, hcd⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
  refine ⟨i, hi, j, hj, ?_⟩
  unfold leafC4
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
  exact hcd

theorem mem_famBranches_sound (d m : Fin 4 → ℚ) (hd : ∀ u, 0 < d u) (hm : ∀ t, 0 ≤ m t)
    (hrect : ∀ a b : ℚ, 0 ≤ a → 0 ≤ b →
      ∑ t : Fin 4, m t * rectG (∑ u : Fin 4, if t ≤ u then d u else 0) a b ≤ a * b)
    (fam : ℕ) (hfam : fam < 24) {f : Form} (hf : f ∈ famBranches fam) :
    0 ≤ evalForm f d m := by
  have hleaf : ∃ i j, i < famDim1 fam ∧ j < famDim2 fam ∧ f ∈ famLeaf fam i j := by
    match fam with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      exact ⟨0, 0, by simp [famDim1], by simp [famDim2], by simpa [famLeaf] using hf⟩
    | 6 | 7 | 8 | 9 | 10 | 11 =>
      obtain ⟨i, hi, hmem⟩ := mem_leafC3_of_mem_cart3 hf
      exact ⟨i, 0, hi, by simp [famDim2], by simpa [famLeaf] using hmem⟩
    | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 =>
      obtain ⟨i, hi, j, hj, hmem⟩ := mem_leafC4_of_mem_cart4 hf
      exact ⟨i, j, hi, hj, hmem⟩
    | _ + 24 => omega
  rcases hleaf with ⟨i, j, hi, hj, hmem⟩
  obtain ⟨cs, hok⟩ := all_famLeaf_ok fam i j hi hj
  exact checkBranchZip_sound d m hd hm hrect _ cs hok f hmem

/-! ### Part 4: Integer Evaluation Identities and Exact `L_mat`, `U_mat`, `H24Holds` Assembly -/

lemma evalFormZ_rForm (d m : Fin 4 → ℕ) (u : Fin 3) :
    evalFormZ (rForm u.val) d m = rVal d m u := by
  match u with
  | ⟨0, _⟩ => unfold evalFormZ rForm Form.zero rVal; simp
  | ⟨1, _⟩ => unfold evalFormZ rForm Form.zero rVal; simp; ring
  | ⟨2, _⟩ => unfold evalFormZ rForm Form.zero rVal; simp; ring

lemma evalFormZ_TForm (d m : Fin 4 → ℕ) :
    evalFormZ TForm d m = TVal d m := by
  unfold TForm TVal
  have h0 : evalFormZ (rForm 0) d m = rVal d m 0 := evalFormZ_rForm d m 0
  have h1 : evalFormZ (rForm 1) d m = rVal d m 1 := evalFormZ_rForm d m 1
  have h2 : evalFormZ (rForm 2) d m = rVal d m 2 := evalFormZ_rForm d m 2
  rw [evalFormZ_add, evalFormZ_add, h0, h1, h2]

lemma evalFormZ_dProdForm (d m : Fin 4 → ℕ) (u v : Fin 3) :
    evalFormZ (dProdForm u.val v.val) d m = (d u.succ : ℤ) * d v.succ := by
  match u, v with
  | ⟨0, _⟩, ⟨0, _⟩ => unfold evalFormZ dProdForm Form.zero; simp
  | ⟨0, _⟩, ⟨1, _⟩ => unfold evalFormZ dProdForm Form.zero; simp
  | ⟨1, _⟩, ⟨0, _⟩ => unfold evalFormZ dProdForm Form.zero; simp; ring
  | ⟨0, _⟩, ⟨2, _⟩ => unfold evalFormZ dProdForm Form.zero; simp
  | ⟨2, _⟩, ⟨0, _⟩ => unfold evalFormZ dProdForm Form.zero; simp; ring
  | ⟨1, _⟩, ⟨1, _⟩ => unfold evalFormZ dProdForm Form.zero; simp
  | ⟨1, _⟩, ⟨2, _⟩ => unfold evalFormZ dProdForm Form.zero; simp
  | ⟨2, _⟩, ⟨1, _⟩ => unfold evalFormZ dProdForm Form.zero; simp; ring
  | ⟨2, _⟩, ⟨2, _⟩ => unfold evalFormZ dProdForm Form.zero; simp

private lemma maskOfFinset_mem_allM4 (A : Finset (Fin 4)) : maskOfFinset A ∈ allM4 := by
  generalize maskOfFinset A = x
  cases x <;> decide

private lemma bits_maskOfFinset (A : Finset (Fin 4)) :
    (b0 (maskOfFinset A) = decide ((0 : Fin 4) ∈ A)) ∧
    (b1 (maskOfFinset A) = decide ((1 : Fin 4) ∈ A)) ∧
    (b2 (maskOfFinset A) = decide ((2 : Fin 4) ∈ A)) ∧
    (b3 (maskOfFinset A) = decide ((3 : Fin 4) ∈ A)) := by
  unfold maskOfFinset
  by_cases h0 : (0 : Fin 4) ∈ A <;> by_cases h1 : (1 : Fin 4) ∈ A <;>
    by_cases h2 : (2 : Fin 4) ∈ A <;> by_cases h3 : (3 : Fin 4) ∈ A <;>
    simp [h0, h1, h2, h3, M4.fromNat, b0, b1, b2, b3]

private lemma n_maskOfFinset (A : Finset (Fin 4)) :
    (n0 (maskOfFinset A) = if (0 : Fin 4) ∈ A then 1 else 0) ∧
    (n1 (maskOfFinset A) = if (1 : Fin 4) ∈ A then 1 else 0) ∧
    (n2 (maskOfFinset A) = if (2 : Fin 4) ∈ A then 1 else 0) ∧
    (n3 (maskOfFinset A) = if (3 : Fin 4) ∈ A then 1 else 0) := by
  unfold maskOfFinset
  by_cases h0 : (0 : Fin 4) ∈ A <;> by_cases h1 : (1 : Fin 4) ∈ A <;>
    by_cases h2 : (2 : Fin 4) ∈ A <;> by_cases h3 : (3 : Fin 4) ∈ A <;>
    simp [h0, h1, h2, h3, M4.fromNat, n0, n1, n2, n3]

private lemma fin4_sum_subset (A : Finset (Fin 4)) (f : Fin 4 → ℤ) :
    ∑ u ∈ A, f u =
      (if (0 : Fin 4) ∈ A then f 0 else 0) + (if (1 : Fin 4) ∈ A then f 1 else 0) +
      (if (2 : Fin 4) ∈ A then f 2 else 0) + (if (3 : Fin 4) ∈ A then f 3 else 0) := by
  have h : A = Finset.univ.filter (fun u : Fin 4 => u ∈ A) := by ext u; simp
  conv_lhs => rw [h]
  rw [Finset.sum_filter, Fin.sum_univ_four]

private lemma fin4_sum_compl_subset (B : Finset (Fin 4)) (f : Fin 4 → ℤ) :
    ∑ v ∈ Bᶜ, f v =
      (if (0 : Fin 4) ∈ B then 0 else f 0) + (if (1 : Fin 4) ∈ B then 0 else f 1) +
      (if (2 : Fin 4) ∈ B then 0 else f 2) + (if (3 : Fin 4) ∈ B then 0 else f 3) := by
  rw [fin4_sum_subset]
  simp only [Finset.mem_compl]
  split_ifs <;> ring

private def indZ (P : Prop) [Decidable P] : ℤ := if P then 1 else 0

lemma evalFormZ_galeForm (d m : Fin 4 → ℕ) (A B : Finset (Fin 4)) :
    evalFormZ (galeForm (maskOfFinset A) (maskOfFinset B)) d m = galeRHS d m A B := by
  unfold galeRHS evalFormZ galeForm
  have hA := n_maskOfFinset A
  have hB := n_maskOfFinset B
  rw [hA.1, hA.2.1, hA.2.2.1, hA.2.2.2, hB.1, hB.2.1, hB.2.2.1, hB.2.2.2]
  rw [fin4_sum_subset A, fin4_sum_compl_subset B, fin4_sum_subset A]
  simp_rw [fin4_sum_subset B]
  have hite_mul : ∀ (P : Prop) [Decidable P] (x : ℤ),
      (if P then x else 0) = indZ P * x := by
    intro P _ x; by_cases hP : P <;> simp [indZ, hP]
  have hite_compl : ∀ (P : Prop) [Decidable P] (x : ℤ),
      (if P then (0 : ℤ) else x) = (1 - indZ P) * x := by
    intro P _ x; by_cases hP : P <;> simp [indZ, hP]
  have hnat_ite : ∀ (P : Prop) [Decidable P],
      ((if P then (1 : ℕ) else 0 : ℕ) : ℤ) = indZ P := by
    intro P _; by_cases hP : P <;> simp [indZ, hP]
  simp only [Nat.cast_add, Nat.cast_mul, hnat_ite, hite_compl, hite_mul]
  ring

private lemma restr3_props (A : Finset (Fin 4)) :
    let ap := restr3 (maskOfFinset A)
    let A' := restrictFin3 A
    ap.length = A'.card ∧
    (∀ u : Fin 3, ap = [u.val] ↔ A' = {u}) ∧
    (∀ u : Fin 3, (ap.length = 2 ∧ compl1 ap = u.val) ↔ A' = ({u} : Finset (Fin 3))ᶜ) ∧
    (∀ d m : Fin 4 → ℕ, evalFormZ (sumRForm ap) d m = ∑ u ∈ A', rVal d m u) := by
  dsimp only
  have hb := bits_maskOfFinset A
  have hm0 : ((0 : Fin 3) ∈ restrictFin3 A) ↔ (1 : Fin 4) ∈ A := by
    simp [restrictFin3]
  have hm1 : ((1 : Fin 3) ∈ restrictFin3 A) ↔ (2 : Fin 4) ∈ A := by
    simp [restrictFin3]
  have hm2 : ((2 : Fin 3) ∈ restrictFin3 A) ↔ (3 : Fin 4) ∈ A := by
    simp [restrictFin3]
  have hA'_eq : restrictFin3 A =
      (if (1 : Fin 4) ∈ A then {(0 : Fin 3)} else ∅) ∪
      ((if (2 : Fin 4) ∈ A then {(1 : Fin 3)} else ∅) ∪
       (if (3 : Fin 4) ∈ A then {(2 : Fin 3)} else ∅)) := by
    ext u
    match u with
    | ⟨0, _⟩ =>
      change (0 : Fin 3) ∈ restrictFin3 A ↔ (0 : Fin 3) ∈ _
      rw [hm0]; simp only [Finset.mem_union]; split_ifs <;> simp_all
    | ⟨1, _⟩ =>
      change (1 : Fin 3) ∈ restrictFin3 A ↔ (1 : Fin 3) ∈ _
      rw [hm1]; simp only [Finset.mem_union]; split_ifs <;> simp_all
    | ⟨2, _⟩ =>
      change (2 : Fin 3) ∈ restrictFin3 A ↔ (2 : Fin 3) ∈ _
      rw [hm2]; simp only [Finset.mem_union]; split_ifs <;> simp_all
  have hap : restr3 (maskOfFinset A) =
      (if (1 : Fin 4) ∈ A then [0] else []) ++
      (if (2 : Fin 4) ∈ A then [1] else []) ++
      (if (3 : Fin 4) ∈ A then [2] else []) := by
    unfold restr3; rw [hb.2.1, hb.2.2.1, hb.2.2.2]; simp
  rw [hap, hA'_eq]
  have hr : ∀ (d m : Fin 4 → ℕ),
      evalFormZ (rForm 0) d m = rVal d m 0 ∧
      evalFormZ (rForm 1) d m = rVal d m 1 ∧
      evalFormZ (rForm 2) d m = rVal d m 2 :=
    fun d m => ⟨evalFormZ_rForm d m 0, evalFormZ_rForm d m 1, evalFormZ_rForm d m 2⟩
  by_cases h1 : (1 : Fin 4) ∈ A <;> by_cases h2 : (2 : Fin 4) ∈ A <;>
    by_cases h3 : (3 : Fin 4) ∈ A <;>
    simp only [h1, h2, h3, ↓reduceIte, List.nil_append, List.append_nil, List.cons_append,
      Finset.empty_union, Finset.union_empty]
  all_goals
    refine ⟨by decide, ?_, ?_, ?_⟩
    · intro u; fin_cases u <;> decide
    · intro u; fin_cases u <;> (unfold compl1; decide)
    · intro d m
      have hrm := hr d m
      simp only [sumRForm, evalFormZ_add, evalFormZ_zero, hrm.1, hrm.2.1, hrm.2.2,
        Finset.sum_empty, Finset.sum_singleton, Finset.singleton_union,
        Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
        not_false_eq_true, add_zero]

/-- Integer minimum of `evalFormZ f d m` over a list of forms. -/
def listMinZ (d m : Fin 4 → ℕ) : List Form → ℤ
  | [] => 0
  | [f] => evalFormZ f d m
  | f :: g :: rest => min (evalFormZ f d m) (listMinZ d m (g :: rest))

lemma listMinZ_le_of_mem (d m : Fin 4 → ℕ) :
    ∀ {xs : List Form} {f : Form}, f ∈ xs → listMinZ d m xs ≤ evalFormZ f d m := by
  intro xs
  induction xs with
  | nil => intro f hf; simp at hf
  | cons a rest ih =>
    cases rest with
    | nil =>
      intro f hf
      simp only [List.mem_singleton] at hf; subst hf; exact le_rfl
    | cons b tl =>
      intro f hf
      unfold listMinZ
      rcases List.mem_cons.mp hf with rfl | hrest
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (ih hrest)

lemma exists_mem_listMinZ (d m : Fin 4 → ℕ) :
    ∀ {xs : List Form}, xs ≠ [] → ∃ f ∈ xs, listMinZ d m xs = evalFormZ f d m := by
  intro xs
  induction xs with
  | nil => intro h; exact absurd rfl h
  | cons a rest ih =>
    cases rest with
    | nil => intro _; exact ⟨a, List.mem_cons_self, rfl⟩
    | cons b tl =>
      intro _
      obtain ⟨g, hg, heq⟩ := ih (by simp)
      unfold listMinZ
      rcases min_choice (evalFormZ a d m) (listMinZ d m (b :: tl)) with hmin | hmin
      · exact ⟨a, List.mem_cons_self, hmin⟩
      · exact ⟨g, List.mem_cons_of_mem a hg, hmin.trans heq⟩

/-- Exact integer upper box bound `uMat` on `Fin 3 × Fin 3`. -/
def uMat (d m : Fin 4 → ℕ) (u v : Fin 3) : ℤ :=
  listMinZ d m (hiMin u.val v.val)

/-- Exact integer lower box bound `lMat` on `Fin 3 × Fin 3`. -/
def lMat (d m : Fin 4 → ℕ) (u v : Fin 3) : ℤ :=
  - listMinZ d m (nloMin u.val v.val)

private lemma hiMin_ne_nil (u v : Fin 3) : hiMin u.val v.val ≠ [] := by
  fin_cases u <;> fin_cases v <;> decide

private lemma nloMin_ne_nil (u v : Fin 3) : nloMin u.val v.val ≠ [] := by
  fin_cases u <;> fin_cases v <;> decide

private lemma subsetForms_sound {xs ys : List Form} (h : subsetForms xs ys = true) :
    ∀ x ∈ xs, x ∈ ys := by
  unfold subsetForms at h
  rw [List.all_eq_true] at h
  intro x hx
  exact of_decide_eq_true (h x hx)

private lemma rawHiAll_sym (u v : Fin 3) :
    ∀ x ∈ rawHiAll u.val v.val, x ∈ rawHiAll v.val u.val := by
  have h := rawHiAll_sym_ok
  rw [List.all_eq_true] at h
  have hu : u.val ∈ ([0, 1, 2] : List ℕ) := by fin_cases u <;> decide
  have hv : v.val ∈ ([0, 1, 2] : List ℕ) := by fin_cases v <;> decide
  have h1 := h u.val hu
  rw [List.all_eq_true] at h1
  exact subsetForms_sound (h1 v.val hv)

private lemma rawNloAll_sym (u v : Fin 3) :
    ∀ x ∈ rawNloAll u.val v.val, x ∈ rawNloAll v.val u.val := by
  have h := rawNloAll_sym_ok
  rw [List.all_eq_true] at h
  have hu : u.val ∈ ([0, 1, 2] : List ℕ) := by fin_cases u <;> decide
  have hv : v.val ∈ ([0, 1, 2] : List ℕ) := by fin_cases v <;> decide
  have h1 := h u.val hu
  rw [List.all_eq_true] at h1
  exact subsetForms_sound (h1 v.val hv)

private lemma rawNloAll_iff_nloMin (u v : Fin 3) :
    (∀ x ∈ rawNloAll u.val v.val, x ∈ nloMin u.val v.val) ∧
    (∀ x ∈ nloMin u.val v.val, x ∈ rawNloAll u.val v.val) := by
  have h := nloAll_subset_nloMin_ok
  rw [List.all_eq_true] at h
  have hu : u.val ∈ ([0, 1, 2] : List ℕ) := by fin_cases u <;> decide
  have hv : v.val ∈ ([0, 1, 2] : List ℕ) := by fin_cases v <;> decide
  have h1 := h u.val hu
  rw [List.all_eq_true] at h1
  have h2 := h1 v.val hv
  simp only [Bool.and_eq_true] at h2
  exact ⟨subsetForms_sound h2.1, subsetForms_sound h2.2⟩

private lemma hiMin_props (u v : Fin 3) :
    (∀ x ∈ hiMin u.val v.val, x ∈ rawHiAll u.val v.val) ∧
    (dProdForm u.val v.val ∈ hiMin u.val v.val) ∧
    (∀ b ∈ rawHiAll u.val v.val,
      b ∈ hiMin u.val v.val ∨ Form.sub b (dProdForm u.val v.val) ∈ offDiagDiffs) := by
  have h := hiAll_subset_hiMin_or_offdiag_ok
  rw [List.all_eq_true] at h
  have hu : u.val ∈ ([0, 1, 2] : List ℕ) := by fin_cases u <;> decide
  have hv : v.val ∈ ([0, 1, 2] : List ℕ) := by fin_cases v <;> decide
  have h1 := h u.val hu
  rw [List.all_eq_true] at h1
  have h2 := h1 v.val hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  refine ⟨subsetForms_sound h2.1.1, h2.1.2, ?_⟩
  intro b hb
  have h3 := List.all_eq_true.mp h2.2 b hb
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h3
  rcases h3 with hmem | ⟨_, hoff⟩
  · exact Or.inl hmem
  · exact Or.inr hoff

private lemma q4_const_cuts_holds (d m : Fin 4 → ℕ)
    (hconst_mem : ∀ f ∈ constCuts, 0 ≤ evalFormZ f d m) (A B : Finset (Fin 4)) :
    let A' := restrictFin3 A
    let B' := restrictFin3 B
    (A'.card = 0 ∨ B'.card = 0 → 0 ≤ galeRHS d m A B) ∧
    (A'.card = 3 → ∑ v ∈ B', rVal d m v ≤ galeRHS d m A B) ∧
    (B'.card = 3 → ∑ u ∈ A', rVal d m u ≤ galeRHS d m A B) := by
  have hA := restr3_props A
  have hB := restr3_props B
  have ham : maskOfFinset A ∈ allM4 := maskOfFinset_mem_allM4 A
  have hbm : maskOfFinset B ∈ allM4 := maskOfFinset_mem_allM4 B
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have hcond :
        ((restr3 (maskOfFinset A)).length == 0 ||
          (restr3 (maskOfFinset B)).length == 0) = true := by
      rw [hA.1, hB.1]; rcases h0 with h | h <;> simp [h]
    have hmem : galeForm (maskOfFinset A) (maskOfFinset B) ∈ constCuts := by
      unfold constCuts
      rw [List.mem_flatMap]; refine ⟨maskOfFinset A, ham, ?_⟩
      rw [List.mem_flatMap]; refine ⟨maskOfFinset B, hbm, ?_⟩
      simp [hcond]
    have hnn := hconst_mem _ hmem
    rwa [evalFormZ_galeForm] at hnn
  · intro hA3
    by_cases hB0 : (restrictFin3 B).card = 0
    · have hBe : restrictFin3 B = ∅ := Finset.card_eq_zero.mp hB0
      rw [hBe, Finset.sum_empty]
      have hcond :
          ((restr3 (maskOfFinset A)).length == 0 ||
            (restr3 (maskOfFinset B)).length == 0) = true := by
        rw [hB.1, hB0]; simp
      have hmem : galeForm (maskOfFinset A) (maskOfFinset B) ∈ constCuts := by
        unfold constCuts
        rw [List.mem_flatMap]; refine ⟨maskOfFinset A, ham, ?_⟩
        rw [List.mem_flatMap]; refine ⟨maskOfFinset B, hbm, ?_⟩
        simp [hcond]
      have hnn := hconst_mem _ hmem
      rwa [evalFormZ_galeForm] at hnn
    · have hcond0 :
          ((restr3 (maskOfFinset A)).length == 0 ||
            (restr3 (maskOfFinset B)).length == 0) = false := by
        rw [hA.1, hB.1, hA3]; simp [hB0]
      have hcond3 : ((restr3 (maskOfFinset A)).length == 3) = true := by rw [hA.1, hA3]; rfl
      have hmem : Form.sub (galeForm (maskOfFinset A) (maskOfFinset B))
          (sumRForm (restr3 (maskOfFinset B))) ∈ constCuts := by
        unfold constCuts
        rw [List.mem_flatMap]; refine ⟨maskOfFinset A, ham, ?_⟩
        rw [List.mem_flatMap]; refine ⟨maskOfFinset B, hbm, ?_⟩
        simp [hcond0, hcond3]
      have hnn := hconst_mem _ hmem
      rw [evalFormZ_sub, evalFormZ_galeForm, hB.2.2.2 d m] at hnn
      linarith only [hnn]
  · intro hB3
    by_cases hA0 : (restrictFin3 A).card = 0
    · have hAe : restrictFin3 A = ∅ := Finset.card_eq_zero.mp hA0
      rw [hAe, Finset.sum_empty]
      have hcond :
          ((restr3 (maskOfFinset A)).length == 0 ||
            (restr3 (maskOfFinset B)).length == 0) = true := by
        rw [hA.1, hA0]; simp
      have hmem : galeForm (maskOfFinset A) (maskOfFinset B) ∈ constCuts := by
        unfold constCuts
        rw [List.mem_flatMap]; refine ⟨maskOfFinset A, ham, ?_⟩
        rw [List.mem_flatMap]; refine ⟨maskOfFinset B, hbm, ?_⟩
        simp [hcond]
      have hnn := hconst_mem _ hmem
      rwa [evalFormZ_galeForm] at hnn
    · by_cases hA3 : (restrictFin3 A).card = 3
      · have hAeq : restrictFin3 A = Finset.univ :=
          Finset.eq_univ_of_card _ (by simpa using hA3)
        have hBeq : restrictFin3 B = Finset.univ :=
          Finset.eq_univ_of_card _ (by simpa using hB3)
        rw [hAeq, ← hBeq]
        have hcond0 :
            ((restr3 (maskOfFinset A)).length == 0 ||
              (restr3 (maskOfFinset B)).length == 0) = false := by
          rw [hA.1, hB.1, hA3, hB3]; simp
        have hcond3 : ((restr3 (maskOfFinset A)).length == 3) = true := by rw [hA.1, hA3]; rfl
        have hmem : Form.sub (galeForm (maskOfFinset A) (maskOfFinset B))
            (sumRForm (restr3 (maskOfFinset B))) ∈ constCuts := by
          unfold constCuts
          rw [List.mem_flatMap]; refine ⟨maskOfFinset A, ham, ?_⟩
          rw [List.mem_flatMap]; refine ⟨maskOfFinset B, hbm, ?_⟩
          simp [hcond0, hcond3]
        have hnn := hconst_mem _ hmem
        rw [evalFormZ_sub, evalFormZ_galeForm, hB.2.2.2 d m] at hnn
        linarith only [hnn]
      · have hcond0 :
            ((restr3 (maskOfFinset A)).length == 0 ||
              (restr3 (maskOfFinset B)).length == 0) = false := by
          rw [hA.1, hB.1, hB3]; simp [hA0]
        have hcondA3 : ((restr3 (maskOfFinset A)).length == 3) = false := by
          rw [hA.1]; simp [hA3]
        have hcondB3 : ((restr3 (maskOfFinset B)).length == 3) = true := by rw [hB.1, hB3]; rfl
        have hmem : Form.sub (galeForm (maskOfFinset A) (maskOfFinset B))
            (sumRForm (restr3 (maskOfFinset A))) ∈ constCuts := by
          unfold constCuts
          rw [List.mem_flatMap]; refine ⟨maskOfFinset A, ham, ?_⟩
          rw [List.mem_flatMap]; refine ⟨maskOfFinset B, hbm, ?_⟩
          simp [hcond0, hcondA3, hcondB3]
        have hnn := hconst_mem _ hmem
        rw [evalFormZ_sub, evalFormZ_galeForm, hA.2.2.2 d m] at hnn
        linarith only [hnn]

private lemma q4_gale_bounds_holds (d m : Fin 4 → ℕ)
    (hU_le_raw : ∀ (u v : Fin 3), ∀ b ∈ rawHiAll u.val v.val, uMat d m u v ≤ evalFormZ b d m)
    (hL_ge_raw : ∀ (u v : Fin 3), ∀ b ∈ rawNloAll u.val v.val, -evalFormZ b d m ≤ lMat d m u v)
    (A B : Finset (Fin 4)) :
    let A' := restrictFin3 A
    let B' := restrictFin3 B
    (∀ u v, A' = {u} → B' = {v} → uMat d m u v ≤ galeRHS d m A B) ∧
    (∀ u v3, A' = {u} → B' = ({v3} : Finset (Fin 3))ᶜ →
      rVal d m u - galeRHS d m A B ≤ lMat d m u v3) ∧
    (∀ u3 v, A' = ({u3} : Finset (Fin 3))ᶜ → B' = {v} →
      rVal d m v - galeRHS d m A B ≤ lMat d m u3 v) ∧
    (∀ u3 v3, A' = ({u3} : Finset (Fin 3))ᶜ → B' = ({v3} : Finset (Fin 3))ᶜ →
      uMat d m u3 v3 ≤ galeRHS d m A B - TVal d m + rVal d m u3 + rVal d m v3) := by
  have hA := restr3_props A
  have hB := restr3_props B
  have ham : maskOfFinset A ∈ allM4 := maskOfFinset_mem_allM4 A
  have hbm : maskOfFinset B ∈ allM4 := maskOfFinset_mem_allM4 B
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v hu hv
    have hap : restr3 (maskOfFinset A) = [u.val] := (hA.2.1 u).mpr hu
    have hbp : restr3 (maskOfFinset B) = [v.val] := (hB.2.1 v).mpr hv
    have hmem : galeForm (maskOfFinset A) (maskOfFinset B) ∈ rawHiAll u.val v.val := by
      unfold rawHiAll; rw [List.mem_append]; right
      unfold galeHi; rw [List.mem_flatMap]; refine ⟨maskOfFinset A, ham, ?_⟩
      rw [List.mem_flatMap]; refine ⟨maskOfFinset B, hbm, ?_⟩
      simp [hap, hbp]
    have h1 := hU_le_raw u v _ hmem
    rwa [evalFormZ_galeForm] at h1
  · intro u v3 hu hv3
    have hap : restr3 (maskOfFinset A) = [u.val] := (hA.2.1 u).mpr hu
    have hbp := (hB.2.2.1 v3).mpr hv3
    have hmem : Form.sub (galeForm (maskOfFinset A) (maskOfFinset B)) (rForm u.val) ∈
        rawNloAll u.val v3.val := by
      unfold rawNloAll; rw [List.mem_append]; right
      unfold galeNlo; rw [List.mem_flatMap]; refine ⟨maskOfFinset A, ham, ?_⟩
      rw [List.mem_flatMap]; refine ⟨maskOfFinset B, hbm, ?_⟩
      simp [hap, hbp.1, hbp.2]
    have h1 := hL_ge_raw u v3 _ hmem
    rw [evalFormZ_sub, evalFormZ_galeForm, evalFormZ_rForm] at h1
    linarith only [h1]
  · intro u3 v hu3 hv
    have hap := (hA.2.2.1 u3).mpr hu3
    have hbp : restr3 (maskOfFinset B) = [v.val] := (hB.2.1 v).mpr hv
    have hmem : Form.sub (galeForm (maskOfFinset A) (maskOfFinset B)) (rForm v.val) ∈
        rawNloAll u3.val v.val := by
      unfold rawNloAll; rw [List.mem_append]; right
      unfold galeNlo; rw [List.mem_flatMap]; refine ⟨maskOfFinset A, ham, ?_⟩
      rw [List.mem_flatMap]; refine ⟨maskOfFinset B, hbm, ?_⟩
      have hlen1 : ¬ (restr3 (maskOfFinset A) == [u3.val]) = true := by
        intro heq; have := congrArg List.length (beq_iff_eq.mp heq); simp [hap.1] at this
      simp [hlen1, hap.1, hap.2, hbp]
    have h1 := hL_ge_raw u3 v _ hmem
    rw [evalFormZ_sub, evalFormZ_galeForm, evalFormZ_rForm] at h1
    linarith only [h1]
  · intro u3 v3 hu3 hv3
    have hap := (hA.2.2.1 u3).mpr hu3
    have hbp := (hB.2.2.1 v3).mpr hv3
    have hmem : Form.add (Form.add (Form.sub (galeForm (maskOfFinset A) (maskOfFinset B)) TForm)
        (rForm u3.val)) (rForm v3.val) ∈ rawHiAll u3.val v3.val := by
      unfold rawHiAll; rw [List.mem_append]; right
      unfold galeHi; rw [List.mem_flatMap]; refine ⟨maskOfFinset A, ham, ?_⟩
      rw [List.mem_flatMap]; refine ⟨maskOfFinset B, hbm, ?_⟩
      have hlen1 : ¬ (restr3 (maskOfFinset A) == [u3.val]) = true := by
        intro heq; have := congrArg List.length (beq_iff_eq.mp heq); simp [hap.1] at this
      simp [hlen1, hap.1, hap.2, hbp.1, hbp.2]
    have h1 := hU_le_raw u3 v3 _ hmem
    rw [evalFormZ_add, evalFormZ_add, evalFormZ_sub, evalFormZ_galeForm, evalFormZ_TForm,
        evalFormZ_rForm, evalFormZ_rForm] at h1
    linarith only [h1]

private lemma q4_h24_holds (d m : Fin 4 → ℕ)
    (hU_sym : ∀ u v : Fin 3, uMat d m u v = uMat d m v u)
    (hL_sym : ∀ u v : Fin 3, lMat d m u v = lMat d m v u)
    (hfamZ : ∀ (fam : ℕ), fam < 24 → ∀ f ∈ famBranches fam, 0 ≤ evalFormZ f d m) :
    H24Holds (fun u v => (lMat d m u v : ℚ)) (fun u v => (uMat d m u v : ℚ))
      (fun u => (rVal d m u : ℚ)) := by
  have hcart2 : ∀ (fam : ℕ), fam < 24 → ∀ (u v : Fin 3),
      famBranches fam = cart2 (hiMin u.val v.val) (nloMin u.val v.val) Form.zero →
      lMat d m u v ≤ uMat d m u v := by
    intro fam hfam u v heq
    obtain ⟨a, ha, ha_eq⟩ := exists_mem_listMinZ d m (hiMin_ne_nil u v)
    obtain ⟨b, hb, hb_eq⟩ := exists_mem_listMinZ d m (nloMin_ne_nil u v)
    have hmem : Form.add (Form.add a b) Form.zero ∈ famBranches fam := by
      rw [heq]; unfold cart2; rw [List.mem_flatMap]
      exact ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩
    have hnn := hfamZ fam hfam _ hmem
    rw [evalFormZ_add, evalFormZ_add, evalFormZ_zero] at hnn
    unfold uMat lMat; linarith only [ha_eq, hb_eq, hnn]
  have hrowU : ∀ (fam : ℕ), fam < 24 → ∀ (u : Fin 3),
      famBranches fam = cart3 (hiMin u.val 0) (hiMin u.val 1) (hiMin u.val 2)
        (Form.scale (-1) (rForm u.val)) →
      rVal d m u ≤ uMat d m u 0 + uMat d m u 1 + uMat d m u 2 := by
    intro fam hfam u heq
    obtain ⟨a, ha, ha_eq⟩ := exists_mem_listMinZ d m (hiMin_ne_nil u 0)
    obtain ⟨b, hb, hb_eq⟩ := exists_mem_listMinZ d m (hiMin_ne_nil u 1)
    obtain ⟨c, hc, hc_eq⟩ := exists_mem_listMinZ d m (hiMin_ne_nil u 2)
    have hmem : Form.add (Form.add (Form.add a b) c) (Form.scale (-1) (rForm u.val)) ∈
        famBranches fam := by
      rw [heq]; unfold cart3; rw [List.mem_flatMap]
      exact ⟨a, ha, List.mem_flatMap.mpr ⟨b, hb, List.mem_map.mpr ⟨c, hc, rfl⟩⟩⟩
    have hnn := hfamZ fam hfam _ hmem
    rw [evalFormZ_add, evalFormZ_add, evalFormZ_add, evalFormZ_scale, evalFormZ_rForm] at hnn
    unfold uMat; linarith only [ha_eq, hb_eq, hc_eq, hnn]
  have hrowL : ∀ (fam : ℕ), fam < 24 → ∀ (u : Fin 3),
      famBranches fam = cart3 (nloMin u.val 0) (nloMin u.val 1) (nloMin u.val 2) (rForm u.val) →
      lMat d m u 0 + lMat d m u 1 + lMat d m u 2 ≤ rVal d m u := by
    intro fam hfam u heq
    obtain ⟨a, ha, ha_eq⟩ := exists_mem_listMinZ d m (nloMin_ne_nil u 0)
    obtain ⟨b, hb, hb_eq⟩ := exists_mem_listMinZ d m (nloMin_ne_nil u 1)
    obtain ⟨c, hc, hc_eq⟩ := exists_mem_listMinZ d m (nloMin_ne_nil u 2)
    have hmem : Form.add (Form.add (Form.add a b) c) (rForm u.val) ∈ famBranches fam := by
      rw [heq]; unfold cart3; rw [List.mem_flatMap]
      exact ⟨a, ha, List.mem_flatMap.mpr ⟨b, hb, List.mem_map.mpr ⟨c, hc, rfl⟩⟩⟩
    have hnn := hfamZ fam hfam _ hmem
    rw [evalFormZ_add, evalFormZ_add, evalFormZ_add, evalFormZ_rForm] at hnn
    unfold lMat; linarith only [ha_eq, hb_eq, hc_eq, hnn]
  have hsq2 : ∀ (fam : ℕ), fam < 24 → ∀ (i j k : Fin 3),
      famBranches fam = cart4 (hiMin i.val i.val) (hiMin i.val j.val)
        (hiMin j.val j.val) (nloMin k.val k.val) 2 1
        (Form.add (Form.sub (Form.sub Form.zero (rForm i.val)) (rForm j.val)) (rForm k.val)) →
      rVal d m i + rVal d m j - rVal d m k ≤
        (uMat d m i i + 2 * uMat d m i j + uMat d m j j) - lMat d m k k := by
    intro fam hfam i j k heq
    obtain ⟨a, ha, ha_eq⟩ := exists_mem_listMinZ d m (hiMin_ne_nil i i)
    obtain ⟨b, hb, hb_eq⟩ := exists_mem_listMinZ d m (hiMin_ne_nil i j)
    obtain ⟨c, hc, hc_eq⟩ := exists_mem_listMinZ d m (hiMin_ne_nil j j)
    obtain ⟨e, he, he_eq⟩ := exists_mem_listMinZ d m (nloMin_ne_nil k k)
    have hmem : Form.add (Form.add (Form.add (Form.add a (Form.scale 2 b)) (Form.scale 1 c)) e)
        (Form.add (Form.sub (Form.sub Form.zero (rForm i.val)) (rForm j.val)) (rForm k.val)) ∈
        famBranches fam := by
      rw [heq]; unfold cart4; rw [List.mem_flatMap]
      exact ⟨a, ha, List.mem_flatMap.mpr
        ⟨b, hb, List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨e, he, rfl⟩⟩⟩⟩
    have hnn := hfamZ fam hfam _ hmem
    simp only [evalFormZ_add, evalFormZ_sub, evalFormZ_scale, evalFormZ_zero,
      evalFormZ_rForm] at hnn
    unfold uMat lMat; linarith only [ha_eq, hb_eq, hc_eq, he_eq, hnn]
  have hsq1 : ∀ (fam : ℕ), fam < 24 → ∀ (k i j : Fin 3),
      famBranches fam = cart4 (hiMin k.val k.val) (nloMin i.val i.val)
        (nloMin i.val j.val) (nloMin j.val j.val) 1 2
        (Form.add (Form.add (Form.scale (-1) (rForm k.val)) (rForm i.val)) (rForm j.val)) →
      rVal d m k - rVal d m i - rVal d m j ≤
        uMat d m k k - (lMat d m i i + 2 * lMat d m i j + lMat d m j j) := by
    intro fam hfam k i j heq
    obtain ⟨a, ha, ha_eq⟩ := exists_mem_listMinZ d m (hiMin_ne_nil k k)
    obtain ⟨b, hb, hb_eq⟩ := exists_mem_listMinZ d m (nloMin_ne_nil i i)
    obtain ⟨c, hc, hc_eq⟩ := exists_mem_listMinZ d m (nloMin_ne_nil i j)
    obtain ⟨e, he, he_eq⟩ := exists_mem_listMinZ d m (nloMin_ne_nil j j)
    have hmem : Form.add (Form.add (Form.add (Form.add a (Form.scale 1 b)) (Form.scale 2 c)) e)
        (Form.add (Form.add (Form.scale (-1) (rForm k.val)) (rForm i.val)) (rForm j.val)) ∈
        famBranches fam := by
      rw [heq]; unfold cart4; rw [List.mem_flatMap]
      exact ⟨a, ha, List.mem_flatMap.mpr
        ⟨b, hb, List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨e, he, rfl⟩⟩⟩⟩
    have hnn := hfamZ fam hfam _ hmem
    simp only [evalFormZ_add, evalFormZ_scale, evalFormZ_rForm] at hnn
    unfold uMat lMat; linarith only [ha_eq, hb_eq, hc_eq, he_eq, hnn]
  have hoff_fam : ∀ (fam : ℕ), fam < 24 → ∀ (i j k : Fin 3),
      famBranches fam = cart4 (hiMin i.val i.val) (hiMin i.val k.val)
        (nloMin j.val j.val) (nloMin j.val k.val) 1 1
        (Form.sub (rForm j.val) (rForm i.val)) →
      rVal d m i - rVal d m j ≤
        (uMat d m i i + uMat d m i k) - (lMat d m j j + lMat d m j k) := by
    intro fam hfam i j k heq
    obtain ⟨a, ha, ha_eq⟩ := exists_mem_listMinZ d m (hiMin_ne_nil i i)
    obtain ⟨b, hb, hb_eq⟩ := exists_mem_listMinZ d m (hiMin_ne_nil i k)
    obtain ⟨c, hc, hc_eq⟩ := exists_mem_listMinZ d m (nloMin_ne_nil j j)
    obtain ⟨e, he, he_eq⟩ := exists_mem_listMinZ d m (nloMin_ne_nil j k)
    have hmem : Form.add (Form.add (Form.add (Form.add a (Form.scale 1 b)) (Form.scale 1 c)) e)
        (Form.sub (rForm j.val) (rForm i.val)) ∈ famBranches fam := by
      rw [heq]; unfold cart4; rw [List.mem_flatMap]
      exact ⟨a, ha, List.mem_flatMap.mpr
        ⟨b, hb, List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨e, he, rfl⟩⟩⟩⟩
    have hnn := hfamZ fam hfam _ hmem
    simp only [evalFormZ_add, evalFormZ_sub, evalFormZ_scale, evalFormZ_rForm] at hnn
    unfold uMat lMat; linarith only [ha_eq, hb_eq, hc_eq, he_eq, hnn]
  refine
    { box_00 := by exact_mod_cast hcart2 0 (by omega) 0 0 rfl
      box_01 := by exact_mod_cast hcart2 1 (by omega) 0 1 rfl
      box_02 := by exact_mod_cast hcart2 2 (by omega) 0 2 rfl
      box_11 := by exact_mod_cast hcart2 3 (by omega) 1 1 rfl
      box_12 := by exact_mod_cast hcart2 4 (by omega) 1 2 rfl
      box_22 := by exact_mod_cast hcart2 5 (by omega) 2 2 rfl
      rowU_0 := by exact_mod_cast hrowU 6 (by omega) 0 rfl
      rowL_0 := by exact_mod_cast hrowL 7 (by omega) 0 rfl
      rowU_1 := by
        have h := hrowU 8 (by omega) 1 rfl
        rw [hU_sym 1 0] at h; exact_mod_cast h
      rowL_1 := by
        have h := hrowL 9 (by omega) 1 rfl
        rw [hL_sym 1 0] at h; exact_mod_cast h
      rowU_2 := by
        have h := hrowU 10 (by omega) 2 rfl
        rw [hU_sym 2 0, hU_sym 2 1] at h; exact_mod_cast h
      rowL_2 := by
        have h := hrowL 11 (by omega) 2 rfl
        rw [hL_sym 2 0, hL_sym 2 1] at h; exact_mod_cast h
      sq1_0 := by exact_mod_cast hsq1 13 (by omega) 0 1 2 rfl
      sq2_0 := by exact_mod_cast hsq2 12 (by omega) 1 2 0 rfl
      sq1_1 := by exact_mod_cast hsq1 15 (by omega) 1 0 2 rfl
      sq2_1 := by exact_mod_cast hsq2 14 (by omega) 0 2 1 rfl
      sq1_2 := by exact_mod_cast hsq1 17 (by omega) 2 0 1 rfl
      sq2_2 := by exact_mod_cast hsq2 16 (by omega) 0 1 2 rfl
      off_0_1 := by exact_mod_cast hoff_fam 18 (by omega) 0 1 2 rfl
      off_1_0 := by exact_mod_cast hoff_fam 19 (by omega) 1 0 2 rfl
      off_0_2 := by
        have h := hoff_fam 20 (by omega) 0 2 1 rfl
        rw [hL_sym 2 1] at h; exact_mod_cast h
      off_2_0 := by
        have h := hoff_fam 21 (by omega) 2 0 1 rfl
        rw [hU_sym 2 1] at h; exact_mod_cast h
      off_1_2 := by
        have h := hoff_fam 22 (by omega) 1 2 0 rfl
        rw [hU_sym 1 0, hL_sym 2 0] at h; exact_mod_cast h
      off_2_1 := by
        have h := hoff_fam 23 (by omega) 2 1 0 rfl
        rw [hU_sym 2 0, hL_sym 1 0] at h; exact_mod_cast h }

/-- **Theorem 6 (Certificate Soundness Assembly for `q = 4`)**:
For any suffix-wide `q = 4` block diagram `(d, m)` (`∀ u, 0 < d u`), the exact integer matrices
`lMat d m` and `uMat d m` satisfy ALL hypotheses of `fourier_motzkin_H24` and `box_collapse_q4`. -/
theorem q4_certificates_imply_H24 (d m : Fin 4 → ℕ) (hd : ∀ u, 0 < d u)
    (hsw : IsSuffixWide (blockYoungDiagram d m)) :
    (∀ u v, lMat d m u v = lMat d m v u) ∧
    (∀ u v, uMat d m u v = uMat d m v u) ∧
    (∀ (A B : Finset (Fin 4)),
      let A' := restrictFin3 A
      let B' := restrictFin3 B
      (A'.card = 0 ∨ B'.card = 0 → 0 ≤ galeRHS d m A B) ∧
      (A'.card = 3 → ∑ v ∈ B', rVal d m v ≤ galeRHS d m A B) ∧
      (B'.card = 3 → ∑ u ∈ A', rVal d m u ≤ galeRHS d m A B)) ∧
    (∀ u v, 0 ≤ lMat d m u v) ∧
    (∀ u v, uMat d m u v ≤ (d u.succ : ℤ) * d v.succ) ∧
    ((m 3 : ℤ) * d 3 ≤ lMat d m 2 2 ∧
     (m 3 : ℤ) * d 3 + (m 2 : ℤ) * ((d 3 : ℤ) - d 2) ≤ lMat d m 2 2 ∧
     (m 2 : ℤ) * ((d 2 : ℤ) - d 3) ≤ lMat d m 1 1) ∧
    (uMat d m 1 0 ≤ (m 1 : ℤ) * d 2 ∧ uMat d m 0 1 ≤ (m 1 : ℤ) * d 2 ∧
     uMat d m 0 2 ≤ (m 1 : ℤ) * d 3 ∧ uMat d m 2 0 ≤ (m 1 : ℤ) * d 3) ∧
    (∀ (A B : Finset (Fin 4)),
      let A' := restrictFin3 A
      let B' := restrictFin3 B
      (∀ u v, A' = {u} → B' = {v} → uMat d m u v ≤ galeRHS d m A B) ∧
      (∀ u v3, A' = {u} → B' = ({v3} : Finset (Fin 3))ᶜ →
        rVal d m u - galeRHS d m A B ≤ lMat d m u v3) ∧
      (∀ u3 v, A' = ({u3} : Finset (Fin 3))ᶜ → B' = {v} →
        rVal d m v - galeRHS d m A B ≤ lMat d m u3 v) ∧
      (∀ u3 v3, A' = ({u3} : Finset (Fin 3))ᶜ → B' = ({v3} : Finset (Fin 3))ᶜ →
        uMat d m u3 v3 ≤ galeRHS d m A B - TVal d m + rVal d m u3 + rVal d m v3)) ∧
    H24Holds (fun u v => (lMat d m u v : ℚ)) (fun u v => (uMat d m u v : ℚ))
      (fun u => (rVal d m u : ℚ)) := by
  have hrect_nat := suffixWide_implies_rectWide d m hd hsw
  let dq : Fin 4 → ℚ := fun u => (d u : ℚ)
  let mq : Fin 4 → ℚ := fun t => (m t : ℚ)
  have hdq : ∀ u, 0 < dq u := fun u => Nat.cast_pos.mpr (hd u)
  have hmq : ∀ t, 0 ≤ mq t := fun t => Nat.cast_nonneg (m t)
  have hrect : ∀ a b : ℚ, 0 ≤ a → 0 ≤ b →
      ∑ t : Fin 4, mq t * rectG (∑ u : Fin 4, if t ≤ u then dq u else 0) a b ≤ a * b := by
    intro a b ha hb
    have h := hrect_nat a b ha hb
    have hcast : ∀ t : Fin 4,
        (blockSize d t : ℚ) = ∑ u : Fin 4, if t ≤ u then dq u else 0 := by
      intro t; unfold blockSize; push_cast
      refine Finset.sum_congr rfl fun u _ => by split_ifs <;> simp [dq]
    simpa only [hcast] using h
  have evalZ_of_evalQ : ∀ f : Form, 0 ≤ evalForm f dq mq → 0 ≤ evalFormZ f d m := by
    intro f hf
    rw [← evalFormZ_cast] at hf
    exact_mod_cast hf
  have hconst_mem : ∀ f ∈ constCuts, 0 ≤ evalFormZ f d m := by
    intro f hf
    have hsplit : f ∈ constCuts.take 56 ++ constCuts.drop 56 := by
      rwa [List.take_append_drop]
    rcases List.mem_append.mp hsplit with h0 | h1
    · exact evalZ_of_evalQ f (checkBranchZip_sound dq mq hdq hmq hrect _ _ constCuts_ok_0 f h0)
    · exact evalZ_of_evalQ f (checkBranchZip_sound dq mq hdq hmq hrect _ _ constCuts_ok_1 f h1)
  have hoff_mem : ∀ f ∈ offDiagDiffs, 0 ≤ evalFormZ f d m := fun f hf =>
    evalZ_of_evalQ f (checkBranchZip_sound dq mq hdq hmq hrect _ _ offDiagDiffs_ok f hf)
  have hU_le_raw : ∀ (u v : Fin 3), ∀ b ∈ rawHiAll u.val v.val,
      uMat d m u v ≤ evalFormZ b d m := by
    intro u v b hb
    have hp := hiMin_props u v
    rcases hp.2.2 b hb with hmem | hoff
    · exact listMinZ_le_of_mem d m hmem
    · have hdprod : uMat d m u v ≤ evalFormZ (dProdForm u.val v.val) d m :=
        listMinZ_le_of_mem d m hp.2.1
      have hdiff := hoff_mem _ hoff
      rw [evalFormZ_sub] at hdiff
      linarith only [hdprod, hdiff]
  have hL_ge_raw : ∀ (u v : Fin 3), ∀ b ∈ rawNloAll u.val v.val,
      -evalFormZ b d m ≤ lMat d m u v := by
    intro u v b hb
    have hmem := (rawNloAll_iff_nloMin u v).1 b hb
    have hle := listMinZ_le_of_mem d m hmem
    unfold lMat; linarith only [hle]
  have hU_sym : ∀ u v : Fin 3, uMat d m u v = uMat d m v u := by
    have hle : ∀ u v : Fin 3, uMat d m u v ≤ uMat d m v u := by
      intro u v
      obtain ⟨f, hf, heq⟩ := exists_mem_listMinZ d m (hiMin_ne_nil v u)
      change uMat d m u v ≤ listMinZ d m (hiMin v.val u.val)
      rw [heq]
      exact hU_le_raw u v f (rawHiAll_sym v u f ((hiMin_props v u).1 f hf))
    exact fun u v => le_antisymm (hle u v) (hle v u)
  have hL_sym : ∀ u v : Fin 3, lMat d m u v = lMat d m v u := by
    have hle : ∀ u v : Fin 3, lMat d m v u ≤ lMat d m u v := by
      intro u v
      obtain ⟨f, hf, heq⟩ := exists_mem_listMinZ d m (nloMin_ne_nil v u)
      have h1 := hL_ge_raw u v f (rawNloAll_sym v u f ((rawNloAll_iff_nloMin v u).2 f hf))
      unfold lMat at h1 ⊢
      linarith only [heq, h1]
    exact fun u v => le_antisymm (hle v u) (hle u v)
  have hfamZ : ∀ (fam : ℕ), fam < 24 → ∀ f ∈ famBranches fam, 0 ≤ evalFormZ f d m :=
    fun fam hfam f hf =>
      evalZ_of_evalQ f (mem_famBranches_sound dq mq hdq hmq hrect fam hfam hf)
  refine ⟨hL_sym, hU_sym, q4_const_cuts_holds d m hconst_mem, ?_, ?_, ?_, ?_,
    q4_gale_bounds_holds d m hU_le_raw hL_ge_raw, q4_h24_holds d m hU_sym hL_sym hfamZ⟩
  · intro u v
    have hmem : Form.zero ∈ rawNloAll u.val v.val := by unfold rawNloAll; simp
    have h1 := hL_ge_raw u v Form.zero hmem
    rw [evalFormZ_zero] at h1; linarith only [h1]
  · intro u v
    have hmem : dProdForm u.val v.val ∈ rawHiAll u.val v.val := by unfold rawHiAll; simp
    have h1 := hU_le_raw u v (dProdForm u.val v.val) hmem
    rwa [evalFormZ_dProdForm] at h1
  · refine ⟨?_, ?_, ?_⟩
    · have h1 := hL_ge_raw 2 2 { Form.zero with c33 := 1 }
        (by unfold rawNloAll belowNlo; simp)
      unfold evalFormZ Form.zero at h1; simp at h1; linarith only [h1]
    · have h1 := hL_ge_raw 2 2 { Form.zero with c33 := 1, c23 := 1, c22 := -1 }
        (by unfold rawNloAll belowNlo; simp)
      unfold evalFormZ Form.zero at h1; simp at h1; linarith only [h1]
    · have h1 := hL_ge_raw 1 1 { Form.zero with c22 := 1, c23 := -1 }
        (by unfold rawNloAll belowNlo; simp)
      unfold evalFormZ Form.zero at h1; simp at h1; linarith only [h1]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 := hU_le_raw 1 0 { Form.zero with c12 := -1 }
        (by unfold rawHiAll belowHi; simp)
      unfold evalFormZ Form.zero at h1; simp at h1; linarith only [h1]
    · have h1 := hU_le_raw 0 1 { Form.zero with c12 := -1 }
        (by unfold rawHiAll belowHi; simp)
      unfold evalFormZ Form.zero at h1; simp at h1; linarith only [h1]
    · have h1 := hU_le_raw 0 2 { Form.zero with c13 := -1 }
        (by unfold rawHiAll belowHi; simp)
      unfold evalFormZ Form.zero at h1; simp at h1; linarith only [h1]
    · have h1 := hU_le_raw 2 0 { Form.zero with c13 := -1 }
        (by unfold rawHiAll belowHi; simp)
      unfold evalFormZ Form.zero at h1; simp at h1; linarith only [h1]

end WidePartitionQ4.Cert

end

end Papers.wide_partition_q4
