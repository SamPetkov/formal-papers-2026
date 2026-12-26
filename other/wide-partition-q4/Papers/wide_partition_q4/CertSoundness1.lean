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

public import Papers.wide_partition_q4.DefinitionsAndUnpacking
public import Papers.wide_partition_q4.BoxCollapseAndFlow
public import Papers.wide_partition_q4.DualCollapse2
public import Papers.wide_partition_q4.FourierMotzkinH24
public import Papers.wide_partition_q4.CertCore
public import Papers.wide_partition_q4.CertBatches.AllBatches

/-!
# Certificate Soundness Part 1: Semantics, Theorem-5 Atom Checker, and 32-Cone Rectangle Checker

Parts 1-2 of `CertSoundness` (`checkAtoms_sound` and `checkRectBranch_sound`).
-/

namespace Papers.wide_partition_q4

@[expose] public section

open Finset BigOperators

namespace WidePartitionQ4.Cert

open M4

/-! ### Semantics of `M4`, `Vec4`, and `Form` -/

/-- Extract bit `i : Fin 4` from a 4-bit mask `x : M4`. -/
def bitOf (x : M4) : Fin 4 → Bool
  | ⟨0, _⟩ => b0 x
  | ⟨1, _⟩ => b1 x
  | ⟨2, _⟩ => b2 x
  | ⟨3, _⟩ => b3 x

/-- Convert a 4-bit mask `x : M4` to its subset of `Fin 4`. -/
def maskToFinset (x : M4) : Finset (Fin 4) :=
  Finset.univ.filter fun i => bitOf x i = true

/-- Boolean adjacency predicate encoded by four row masks `r0..r3 : M4`. -/
def edgeOf (r0 r1 r2 r3 : M4) (u v : Fin 4) : Bool :=
  match u with
  | ⟨0, _⟩ => bitOf r0 v
  | ⟨1, _⟩ => bitOf r1 v
  | ⟨2, _⟩ => bitOf r2 v
  | ⟨3, _⟩ => bitOf r3 v

/-- Encode a subset `A : Finset (Fin 4)` as a 4-bit mask `M4`. -/
def maskOfFinset (A : Finset (Fin 4)) : M4 :=
  M4.fromNat
    ((if (0 : Fin 4) ∈ A then 1 else 0) +
     (if (1 : Fin 4) ∈ A then 2 else 0) +
     (if (2 : Fin 4) ∈ A then 4 else 0) +
     (if (3 : Fin 4) ∈ A then 8 else 0))

/-- Evaluate a `Vec4` linear functional on `d : Fin 4 → ℚ`. -/
def evalVec4 (v : Vec4) (d : Fin 4 → ℚ) : ℚ :=
  (v.v0 : ℚ) * d 0 + (v.v1 : ℚ) * d 1 + (v.v2 : ℚ) * d 2 + (v.v3 : ℚ) * d 3

/-- Evaluate the quadratic part `∑ w_{uv} d_u d_v` of a `Form` over `ℚ`. -/
def quadPart (f : Form) (d : Fin 4 → ℚ) : ℚ :=
  (f.w00 : ℚ) * (d 0 * d 0) + (f.w01 : ℚ) * (d 0 * d 1) +
  (f.w02 : ℚ) * (d 0 * d 2) + (f.w03 : ℚ) * (d 0 * d 3) +
  (f.w11 : ℚ) * (d 1 * d 1) + (f.w12 : ℚ) * (d 1 * d 2) + (f.w13 : ℚ) * (d 1 * d 3) +
  (f.w22 : ℚ) * (d 2 * d 2) + (f.w23 : ℚ) * (d 2 * d 3) + (f.w33 : ℚ) * (d 3 * d 3)

/-- Evaluate the linear part `∑ c_{tu} m_t d_u` of a `Form` over `ℚ`. -/
def linPart (f : Form) (d m : Fin 4 → ℚ) : ℚ :=
  (f.c00 : ℚ) * (m 0 * d 0) + (f.c01 : ℚ) * (m 0 * d 1) +
  (f.c02 : ℚ) * (m 0 * d 2) + (f.c03 : ℚ) * (m 0 * d 3) +
  (f.c11 : ℚ) * (m 1 * d 1) + (f.c12 : ℚ) * (m 1 * d 2) + (f.c13 : ℚ) * (m 1 * d 3) +
  (f.c22 : ℚ) * (m 2 * d 2) + (f.c23 : ℚ) * (m 2 * d 3) + (f.c33 : ℚ) * (m 3 * d 3)

/-- Evaluate `quadPart f d - linPart f d m` over `ℚ`. -/
def evalForm (f : Form) (d m : Fin 4 → ℚ) : ℚ :=
  quadPart f d - linPart f d m

/-- Exact integer evaluation of a `Form` on natural block parameters `(d, m)`. -/
def evalFormZ (f : Form) (d m : Fin 4 → ℕ) : ℤ :=
  f.w00 * ((d 0 : ℤ) * d 0) + f.w01 * ((d 0 : ℤ) * d 1) +
  f.w02 * ((d 0 : ℤ) * d 2) + f.w03 * ((d 0 : ℤ) * d 3) +
  f.w11 * ((d 1 : ℤ) * d 1) + f.w12 * ((d 1 : ℤ) * d 2) + f.w13 * ((d 1 : ℤ) * d 3) +
  f.w22 * ((d 2 : ℤ) * d 2) + f.w23 * ((d 2 : ℤ) * d 3) + f.w33 * ((d 3 : ℤ) * d 3) -
  (f.c00 * ((m 0 : ℤ) * d 0) + f.c01 * ((m 0 : ℤ) * d 1) +
   f.c02 * ((m 0 : ℤ) * d 2) + f.c03 * ((m 0 : ℤ) * d 3) +
   f.c11 * ((m 1 : ℤ) * d 1) + f.c12 * ((m 1 : ℤ) * d 2) + f.c13 * ((m 1 : ℤ) * d 3) +
   f.c22 * ((m 2 : ℤ) * d 2) + f.c23 * ((m 2 : ℤ) * d 3) + f.c33 * ((m 3 : ℤ) * d 3))

lemma evalFormZ_cast (f : Form) (d m : Fin 4 → ℕ) :
    (evalFormZ f d m : ℚ) = evalForm f (fun u => (d u : ℚ)) (fun t => (m t : ℚ)) := by
  unfold evalFormZ evalForm quadPart linPart
  push_cast
  ring

lemma evalForm_zero (d m : Fin 4 → ℚ) : evalForm Form.zero d m = 0 := by
  unfold evalForm quadPart linPart Form.zero; simp

lemma evalForm_add (x y : Form) (d m : Fin 4 → ℚ) :
    evalForm (Form.add x y) d m = evalForm x d m + evalForm y d m := by
  unfold evalForm quadPart linPart Form.add; push_cast; ring

lemma evalForm_sub (x y : Form) (d m : Fin 4 → ℚ) :
    evalForm (Form.sub x y) d m = evalForm x d m - evalForm y d m := by
  unfold evalForm quadPart linPart Form.sub; push_cast; ring

lemma evalForm_scale (k : ℤ) (x : Form) (d m : Fin 4 → ℚ) :
    evalForm (Form.scale k x) d m = (k : ℚ) * evalForm x d m := by
  unfold evalForm quadPart linPart Form.scale; push_cast; ring

lemma evalFormZ_zero (d m : Fin 4 → ℕ) : evalFormZ Form.zero d m = 0 := by
  unfold evalFormZ Form.zero; simp

lemma evalFormZ_add (x y : Form) (d m : Fin 4 → ℕ) :
    evalFormZ (Form.add x y) d m = evalFormZ x d m + evalFormZ y d m := by
  unfold evalFormZ Form.add; ring

lemma evalFormZ_sub (x y : Form) (d m : Fin 4 → ℕ) :
    evalFormZ (Form.sub x y) d m = evalFormZ x d m - evalFormZ y d m := by
  unfold evalFormZ Form.sub; ring

lemma evalFormZ_scale (k : ℤ) (x : Form) (d m : Fin 4 → ℕ) :
    evalFormZ (Form.scale k x) d m = k * evalFormZ x d m := by
  unfold evalFormZ Form.scale; ring

lemma evalVec4_zero (d : Fin 4 → ℚ) : evalVec4 Vec4.zero d = 0 := by
  unfold evalVec4 Vec4.zero; simp

lemma evalVec4_add (a b : Vec4) (d : Fin 4 → ℚ) :
    evalVec4 (Vec4.add a b) d = evalVec4 a d + evalVec4 b d := by
  unfold evalVec4 Vec4.add; push_cast; ring

lemma evalVec4_sub (a b : Vec4) (d : Fin 4 → ℚ) :
    evalVec4 (Vec4.sub a b) d = evalVec4 a d - evalVec4 b d := by
  unfold evalVec4 Vec4.sub; push_cast; ring

lemma evalVec4_scale (k : ℤ) (a : Vec4) (d : Fin 4 → ℚ) :
    evalVec4 (Vec4.scale k a) d = (k : ℚ) * evalVec4 a d := by
  unfold evalVec4 Vec4.scale; push_cast; ring

lemma evalVec4_sVec (t : Fin 4) (d : Fin 4 → ℚ) :
    evalVec4 (sVec t.val) d = ∑ u : Fin 4, if t ≤ u then d u else 0 := by
  rw [Fin.sum_univ_four]
  match t with
  | ⟨0, _⟩ => unfold evalVec4 sVec; simp
  | ⟨1, _⟩ => unfold evalVec4 sVec; simp
  | ⟨2, _⟩ => unfold evalVec4 sVec; simp
  | ⟨3, _⟩ => unfold evalVec4 sVec; simp

lemma linPart_eq_sum_formLayerVec (f : Form) (d m : Fin 4 → ℚ) :
    linPart f d m = ∑ t : Fin 4, m t * evalVec4 (formLayerVec f t.val) d := by
  rw [Fin.sum_univ_four]
  unfold linPart evalVec4 formLayerVec
  change _ =
    m 0 * ((f.c00 : ℚ) * d 0 + (f.c01 : ℚ) * d 1 + (f.c02 : ℚ) * d 2 + (f.c03 : ℚ) * d 3) +
    m 1 * ((0 : ℤ) * d 0 + (f.c11 : ℚ) * d 1 + (f.c12 : ℚ) * d 2 + (f.c13 : ℚ) * d 3) +
    m 2 * ((0 : ℤ) * d 0 + (0 : ℤ) * d 1 + (f.c22 : ℚ) * d 2 + (f.c23 : ℚ) * d 3) +
    m 3 * ((0 : ℤ) * d 0 + (0 : ℤ) * d 1 + (0 : ℤ) * d 2 + (f.c33 : ℚ) * d 3)
  push_cast
  ring

lemma quadPart_quadProd (w : ℤ) (a b : Vec4) (d : Fin 4 → ℚ) :
    quadPart (quadProd w a b) d = (w : ℚ) * (evalVec4 a d * evalVec4 b d) := by
  unfold quadPart quadProd evalVec4
  push_cast
  ring

/-! ### Part 1: Soundness of Scaled-by-6 Theorem-5 Atom Checker (`checkAtoms_sound`) -/

private lemma n0_cast (x : M4) : (n0 x : ℚ) = if b0 x then 1 else 0 := by cases x <;> decide
private lemma n1_cast (x : M4) : (n1 x : ℚ) = if b1 x then 1 else 0 := by cases x <;> decide
private lemma n2_cast (x : M4) : (n2 x : ℚ) = if b2 x then 1 else 0 := by cases x <;> decide
private lemma n3_cast (x : M4) : (n3 x : ℚ) = if b3 x then 1 else 0 := by cases x <;> decide

private lemma sub4_sound {a b : M4} (h : sub4 a b = true) :
    ∀ i : Fin 4, bitOf a i = true → bitOf b i = true := by
  unfold sub4 at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  intro i hi
  match i with
  | ⟨0, _⟩ => exact h.1.1.1.elim (fun h0 => absurd hi (by simp [bitOf, h0])) id
  | ⟨1, _⟩ => exact h.1.1.2.elim (fun h1 => absurd hi (by simp [bitOf, h1])) id
  | ⟨2, _⟩ => exact h.1.2.elim (fun h2 => absurd hi (by simp [bitOf, h2])) id
  | ⟨3, _⟩ => exact h.2.elim (fun h3 => absurd hi (by simp [bitOf, h3])) id

private lemma lay1_sound {a : M4} (h : lay1 a = true) :
    ∀ u ∈ maskToFinset a, (1 : Fin 4) ≤ u := by
  unfold lay1 at h
  simp only [Bool.not_eq_true'] at h
  intro u hu
  simp only [maskToFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hu
  match u with
  | ⟨0, _⟩ => exact absurd hu (by simp [bitOf, h])
  | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp [Fin.le_def]

private lemma lay2_sound {a : M4} (h : lay2 a = true) :
    ∀ u ∈ maskToFinset a, (2 : Fin 4) ≤ u := by
  unfold lay2 at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  intro u hu
  simp only [maskToFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hu
  match u with
  | ⟨0, _⟩ => exact absurd hu (by simp [bitOf, h.1])
  | ⟨1, _⟩ => exact absurd hu (by simp [bitOf, h.2])
  | ⟨2, _⟩ | ⟨3, _⟩ => simp [Fin.le_def]

private lemma lay3_sound {a : M4} (h : lay3 a = true) :
    ∀ u ∈ maskToFinset a, (3 : Fin 4) ≤ u := by
  unfold lay3 at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  intro u hu
  simp only [maskToFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hu
  match u with
  | ⟨0, _⟩ => exact absurd hu (by simp [bitOf, h.1.1])
  | ⟨1, _⟩ => exact absurd hu (by simp [bitOf, h.1.2])
  | ⟨2, _⟩ => exact absurd hu (by simp [bitOf, h.2])
  | ⟨3, _⟩ => simp

private lemma rectSub_sound {a b r0 r1 r2 r3 : M4} (h : rectSub a b r0 r1 r2 r3 = true) :
    ∀ u ∈ maskToFinset a, ∀ v ∈ maskToFinset b, edgeOf r0 r1 r2 r3 u v = true := by
  unfold rectSub at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  intro u hu v hv
  simp only [maskToFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
  match u with
  | ⟨0, _⟩ =>
    rcases h.1.1.1 with h0 | h0
    · exact absurd hu (by simp [bitOf, h0])
    · exact sub4_sound h0 v hv
  | ⟨1, _⟩ =>
    rcases h.1.1.2 with h1 | h1
    · exact absurd hu (by simp [bitOf, h1])
    · exact sub4_sound h1 v hv
  | ⟨2, _⟩ =>
    rcases h.1.2 with h2 | h2
    · exact absurd hu (by simp [bitOf, h2])
    · exact sub4_sound h2 v hv
  | ⟨3, _⟩ =>
    rcases h.2 with h3 | h3
    · exact absurd hu (by simp [bitOf, h3])
    · exact sub4_sound h3 v hv

private lemma sum_maskToFinset (a : M4) (d : Fin 4 → ℚ) :
    ∑ u ∈ maskToFinset a, d u =
      (if b0 a then d 0 else 0) + (if b1 a then d 1 else 0) +
      (if b2 a then d 2 else 0) + (if b3 a then d 3 else 0) := by
  unfold maskToFinset
  rw [Finset.sum_filter, Fin.sum_univ_four]
  rfl

private lemma addMu_cast (mu : ℤ) (ba bb : Bool) (acc : ℤ) :
    ((addMu mu ba bb acc : ℤ) : ℚ) =
      (acc : ℚ) + (mu : ℚ) * ((if ba then (1 : ℚ) else 0) + (if bb then (1 : ℚ) else 0) - 1) := by
  cases ba <;> cases bb <;> unfold addMu <;> simp [sub_eq_add_neg]

private def bq (b : Bool) : ℚ := if b = true then 1 else 0

private lemma ite_bool_eq_bq_mul (b : Bool) (x : ℚ) :
    (if b = true then x else 0) = bq b * x := by
  cases b <;> simp [bq]

private lemma n0_bq (x : M4) : (n0 x : ℚ) = bq (b0 x) := by rw [n0_cast]; rfl
private lemma n1_bq (x : M4) : (n1 x : ℚ) = bq (b1 x) := by rw [n1_cast]; rfl
private lemma n2_bq (x : M4) : (n2 x : ℚ) = bq (b2 x) := by rw [n2_cast]; rfl
private lemma n3_bq (x : M4) : (n3 x : ℚ) = bq (b3 x) := by rw [n3_cast]; rfl

private lemma bool_sub_mul (b1 b2 : Bool) (x : ℚ) :
    ((if b1 = true then (1 : ℚ) else 0) + (if b2 = true then 1 else 0) - 1) * x =
      (if b1 = true then x else 0) + (if b2 = true then x else 0) - x := by
  cases b1 <;> cases b2 <;> simp

private lemma mul_mul_le_max {mu lam mt x : ℚ} (hmu0 : 0 ≤ mu) (hmu : mu ≤ lam) (hmt : 0 ≤ mt) :
    mu * mt * x ≤ lam * (mt * max 0 x) := by
  calc mu * mt * x
      ≤ mu * mt * max 0 x := mul_le_mul_of_nonneg_left (le_max_right 0 x) (mul_nonneg hmu0 hmt)
    _ = mu * (mt * max 0 x) := by ring
    _ ≤ lam * (mt * max 0 x) := mul_le_mul_of_nonneg_right hmu (mul_nonneg hmt (le_max_left 0 x))

private lemma inactive_mu_zero {mu : ℕ} {a b : M4}
    (h : ¬ (!(mu == 0 || (a == m0 && b == m0))) = true) :
    ((if a == m0 && b == m0 then (0 : ℤ) else (mu : ℤ) : ℤ) : ℚ) = 0 := by
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.or_eq_true, beq_iff_eq] at h
  split_ifs with hc
  · simp
  · rcases h with hmu | hc'
    · simp [hmu]
    · exact absurd hc' hc

private lemma edgeArea_eq (r0 r1 r2 r3 : M4) (d : Fin 4 → ℚ) :
    (∑ u : Fin 4, ∑ v : Fin 4, if edgeOf r0 r1 r2 r3 u v = true then d u * d v else 0) =
      (n0 r0 : ℚ) * (d 0 * d 0) + ((n1 r0 : ℚ) + n0 r1) * (d 0 * d 1) +
      ((n2 r0 : ℚ) + n0 r2) * (d 0 * d 2) + ((n3 r0 : ℚ) + n0 r3) * (d 0 * d 3) +
      (n1 r1 : ℚ) * (d 1 * d 1) + ((n2 r1 : ℚ) + n1 r2) * (d 1 * d 2) +
      ((n3 r1 : ℚ) + n1 r3) * (d 1 * d 3) + (n2 r2 : ℚ) * (d 2 * d 2) +
      ((n3 r2 : ℚ) + n2 r3) * (d 2 * d 3) + (n3 r3 : ℚ) * (d 3 * d 3) := by
  simp_rw [Fin.sum_univ_four, ite_bool_eq_bq_mul]
  simp only [edgeOf, bitOf, n0_bq, n1_bq, n2_bq, n3_bq]
  ring

private def pick4 {α : Type*} (x0 x1 x2 x3 : α) : Fin 4 → α
  | ⟨0, _⟩ => x0
  | ⟨1, _⟩ => x1
  | ⟨2, _⟩ => x2
  | ⟨3, _⟩ => x3

private lemma mem_if_empty {α : Type*} {p : Prop} [Decidable p] {s : Finset α} {x : α}
    (h : x ∈ if p then s else ∅) : p ∧ x ∈ s := by
  split_ifs at h with hp
  · exact ⟨hp, h⟩
  · simp at h

/-- One valid `Atom6` yields a valid nonnegative quadratic-minus-linear inequality via Theorem 5. -/
private lemma atom6_sound (d m : Fin 4 → ℚ) (hd : ∀ u, 0 < d u) (hm : ∀ t, 0 ≤ m t)
    (hrect : ∀ a b : ℚ, 0 ≤ a → 0 ≤ b →
      ∑ t : Fin 4, m t * rectG (∑ u : Fin 4, if t ≤ u then d u else 0) a b ≤ a * b)
    (a : Atom6)
    (hmu0 : a.mu0 ≤ a.lam) (hmu1 : a.mu1 ≤ a.lam) (hmu2 : a.mu2 ≤ a.lam) (hmu3 : a.mu3 ≤ a.lam)
    (hok0 : a.mu0 == 0 || (a.a0 == m0 && a.b0 == m0) || rectSub a.a0 a.b0 a.r0 a.r1 a.r2 a.r3)
    (hok1 : a.mu1 == 0 || (a.a1 == m0 && a.b1 == m0) ||
      (lay1 a.a1 && lay1 a.b1 && rectSub a.a1 a.b1 a.r0 a.r1 a.r2 a.r3))
    (hok2 : a.mu2 == 0 || (a.a2 == m0 && a.b2 == m0) ||
      (lay2 a.a2 && lay2 a.b2 && rectSub a.a2 a.b2 a.r0 a.r1 a.r2 a.r3))
    (hok3 : a.mu3 == 0 || (a.a3 == m0 && a.b3 == m0) ||
      (lay3 a.a3 && lay3 a.b3 && rectSub a.a3 a.b3 a.r0 a.r1 a.r2 a.r3)) :
    let m0i : ℤ := if a.a0 == m0 && a.b0 == m0 then 0 else a.mu0
    let m1i : ℤ := if a.a1 == m0 && a.b1 == m0 then 0 else a.mu1
    let m2i : ℤ := if a.a2 == m0 && a.b2 == m0 then 0 else a.mu2
    let m3i : ℤ := if a.a3 == m0 && a.b3 == m0 then 0 else a.mu3
    (m0i : ℚ) * m 0 * (((if b0 a.a0 then (1 : ℚ) else 0) + (if b0 a.b0 then 1 else 0) - 1) * d 0 +
                       ((if b1 a.a0 then 1 else 0) + (if b1 a.b0 then 1 else 0) - 1) * d 1 +
                       ((if b2 a.a0 then 1 else 0) + (if b2 a.b0 then 1 else 0) - 1) * d 2 +
                       ((if b3 a.a0 then 1 else 0) + (if b3 a.b0 then 1 else 0) - 1) * d 3) +
    (m1i : ℚ) * m 1 * (((if b1 a.a1 then (1 : ℚ) else 0) + (if b1 a.b1 then 1 else 0) - 1) * d 1 +
                       ((if b2 a.a1 then 1 else 0) + (if b2 a.b1 then 1 else 0) - 1) * d 2 +
                       ((if b3 a.a1 then 1 else 0) + (if b3 a.b1 then 1 else 0) - 1) * d 3) +
    (m2i : ℚ) * m 2 * (((if b2 a.a2 then (1 : ℚ) else 0) + (if b2 a.b2 then 1 else 0) - 1) * d 2 +
                       ((if b3 a.a2 then 1 else 0) + (if b3 a.b2 then 1 else 0) - 1) * d 3) +
    (m3i : ℚ) * m 3 * (((if b3 a.a3 then (1 : ℚ) else 0) + (if b3 a.b3 then 1 else 0) - 1) * d 3) ≤
    (a.lam : ℚ) * (
      (n0 a.r0 : ℚ) * (d 0 * d 0) + ((n1 a.r0 : ℚ) + n0 a.r1) * (d 0 * d 1) +
      ((n2 a.r0 : ℚ) + n0 a.r2) * (d 0 * d 2) + ((n3 a.r0 : ℚ) + n0 a.r3) * (d 0 * d 3) +
      (n1 a.r1 : ℚ) * (d 1 * d 1) + ((n2 a.r1 : ℚ) + n1 a.r2) * (d 1 * d 2) +
      ((n3 a.r1 : ℚ) + n1 a.r3) * (d 1 * d 3) + (n2 a.r2 : ℚ) * (d 2 * d 2) +
      ((n3 a.r2 : ℚ) + n2 a.r3) * (d 2 * d 3) + (n3 a.r3 : ℚ) * (d 3 * d 3)) := by
  dsimp only
  let act0 : Bool := !(a.mu0 == 0 || (a.a0 == m0 && a.b0 == m0))
  let act1 : Bool := !(a.mu1 == 0 || (a.a1 == m0 && a.b1 == m0))
  let act2 : Bool := !(a.mu2 == 0 || (a.a2 == m0 && a.b2 == m0))
  let act3 : Bool := !(a.mu3 == 0 || (a.a3 == m0 && a.b3 == m0))
  let A0 : Finset (Fin 4) := if act0 then maskToFinset a.a0 else ∅
  let B0 : Finset (Fin 4) := if act0 then maskToFinset a.b0 else ∅
  let A1 : Finset (Fin 4) := if act1 then maskToFinset a.a1 else ∅
  let B1 : Finset (Fin 4) := if act1 then maskToFinset a.b1 else ∅
  let A2 : Finset (Fin 4) := if act2 then maskToFinset a.a2 else ∅
  let B2 : Finset (Fin 4) := if act2 then maskToFinset a.b2 else ∅
  let A3 : Finset (Fin 4) := if act3 then maskToFinset a.a3 else ∅
  let B3 : Finset (Fin 4) := if act3 then maskToFinset a.b3 else ∅
  have hact0_sub : act0 = true → rectSub a.a0 a.b0 a.r0 a.r1 a.r2 a.r3 = true := by
    intro ha; simp only [act0, Bool.not_eq_true'] at ha; simpa [ha] using hok0
  have hact1_sub : act1 = true →
      lay1 a.a1 = true ∧ lay1 a.b1 = true ∧ rectSub a.a1 a.b1 a.r0 a.r1 a.r2 a.r3 = true := by
    intro ha; simp only [act1, Bool.not_eq_true'] at ha
    simp only [ha, Bool.false_or, Bool.and_eq_true] at hok1; exact ⟨hok1.1.1, hok1.1.2, hok1.2⟩
  have hact2_sub : act2 = true →
      lay2 a.a2 = true ∧ lay2 a.b2 = true ∧ rectSub a.a2 a.b2 a.r0 a.r1 a.r2 a.r3 = true := by
    intro ha; simp only [act2, Bool.not_eq_true'] at ha
    simp only [ha, Bool.false_or, Bool.and_eq_true] at hok2; exact ⟨hok2.1.1, hok2.1.2, hok2.2⟩
  have hact3_sub : act3 = true →
      lay3 a.a3 = true ∧ lay3 a.b3 = true ∧ rectSub a.a3 a.b3 a.r0 a.r1 a.r2 a.r3 = true := by
    intro ha; simp only [act3, Bool.not_eq_true'] at ha
    simp only [ha, Bool.false_or, Bool.and_eq_true] at hok3; exact ⟨hok3.1.1, hok3.1.2, hok3.2⟩
  have hT5 := dual_collapse_01 d m hd hm hrect (edgeOf a.r0 a.r1 a.r2 a.r3)
    (pick4 A0 A1 A2 A3) (pick4 B0 B1 B2 B3)
    (fun t u hu => match t with
      | ⟨0, _⟩ => Fin.zero_le u
      | ⟨1, _⟩ => let ⟨h1, hu⟩ := mem_if_empty hu; lay1_sound (hact1_sub h1).1 u hu
      | ⟨2, _⟩ => let ⟨h2, hu⟩ := mem_if_empty hu; lay2_sound (hact2_sub h2).1 u hu
      | ⟨3, _⟩ => let ⟨h3, hu⟩ := mem_if_empty hu; lay3_sound (hact3_sub h3).1 u hu)
    (fun t v hv => match t with
      | ⟨0, _⟩ => Fin.zero_le v
      | ⟨1, _⟩ => let ⟨h1, hv⟩ := mem_if_empty hv; lay1_sound (hact1_sub h1).2.1 v hv
      | ⟨2, _⟩ => let ⟨h2, hv⟩ := mem_if_empty hv; lay2_sound (hact2_sub h2).2.1 v hv
      | ⟨3, _⟩ => let ⟨h3, hv⟩ := mem_if_empty hv; lay3_sound (hact3_sub h3).2.1 v hv)
    (fun t u hu v hv => match t with
      | ⟨0, _⟩ =>
        let ⟨h0, hu⟩ := mem_if_empty hu; let ⟨_, hv⟩ := mem_if_empty hv
        rectSub_sound (hact0_sub h0) u hu v hv
      | ⟨1, _⟩ =>
        let ⟨h1, hu⟩ := mem_if_empty hu; let ⟨_, hv⟩ := mem_if_empty hv
        rectSub_sound (hact1_sub h1).2.2 u hu v hv
      | ⟨2, _⟩ =>
        let ⟨h2, hu⟩ := mem_if_empty hu; let ⟨_, hv⟩ := mem_if_empty hv
        rectSub_sound (hact2_sub h2).2.2 u hu v hv
      | ⟨3, _⟩ =>
        let ⟨h3, hu⟩ := mem_if_empty hu; let ⟨_, hv⟩ := mem_if_empty hv
        rectSub_sound (hact3_sub h3).2.2 u hu v hv)
  rw [edgeArea_eq, Fin.sum_univ_four] at hT5
  have hlam : (0 : ℚ) ≤ (a.lam : ℚ) := Nat.cast_nonneg _
  have hT5_mul := mul_le_mul_of_nonneg_left hT5 hlam
  -- Bound each of the 4 layers individually against `a.lam * m t * max 0 (...)`!
  have hs0 : (∑ u : Fin 4, if (0 : Fin 4) ≤ u then d u else 0) = d 0 + d 1 + d 2 + d 3 := by
    rw [← evalVec4_sVec 0 d]; unfold evalVec4 sVec; simp
  have hs1 : (∑ u : Fin 4, if (1 : Fin 4) ≤ u then d u else 0) = d 1 + d 2 + d 3 := by
    rw [← evalVec4_sVec 1 d]; unfold evalVec4 sVec; simp
  have hs2 : (∑ u : Fin 4, if (2 : Fin 4) ≤ u then d u else 0) = d 2 + d 3 := by
    rw [← evalVec4_sVec 2 d]; unfold evalVec4 sVec; simp
  have hs3 : (∑ u : Fin 4, if (3 : Fin 4) ≤ u then d u else 0) = d 3 := by
    rw [← evalVec4_sVec 3 d]; unfold evalVec4 sVec; simp
  have hL0 : ((if a.a0 == m0 && a.b0 == m0 then (0 : ℤ) else a.mu0 : ℤ) : ℚ) * m 0 *
      (((if b0 a.a0 then (1 : ℚ) else 0) + (if b0 a.b0 then 1 else 0) - 1) * d 0 +
       ((if b1 a.a0 then 1 else 0) + (if b1 a.b0 then 1 else 0) - 1) * d 1 +
       ((if b2 a.a0 then 1 else 0) + (if b2 a.b0 then 1 else 0) - 1) * d 2 +
       ((if b3 a.a0 then 1 else 0) + (if b3 a.b0 then 1 else 0) - 1) * d 3) ≤
      (a.lam : ℚ) * (m 0 * max 0
        ((∑ u ∈ A0, d u) + (∑ v ∈ B0, d v) - ∑ u : Fin 4, if (0 : Fin 4) ≤ u then d u else 0)) := by
    by_cases hact : act0 = true
    · have hnz : ¬ (a.a0 == m0 && a.b0 == m0) = true := by
        simp only [act0, Bool.not_eq_true', Bool.or_eq_false_iff] at hact; simp [hact.2]
      simp only [hnz, ↓reduceIte, A0, B0, hact, sum_maskToFinset, hs0, bool_sub_mul]
      have hlin : ((if b0 a.a0 = true then d 0 else 0) + (if b0 a.b0 = true then d 0 else 0) - d 0 +
          ((if b1 a.a0 = true then d 1 else 0) + (if b1 a.b0 = true then d 1 else 0) - d 1) +
          ((if b2 a.a0 = true then d 2 else 0) + (if b2 a.b0 = true then d 2 else 0) - d 2) +
          ((if b3 a.a0 = true then d 3 else 0) + (if b3 a.b0 = true then d 3 else 0) - d 3)) =
          ((if b0 a.a0 = true then d 0 else 0) + (if b1 a.a0 = true then d 1 else 0) +
           (if b2 a.a0 = true then d 2 else 0) + (if b3 a.a0 = true then d 3 else 0)) +
          ((if b0 a.b0 = true then d 0 else 0) + (if b1 a.b0 = true then d 1 else 0) +
           (if b2 a.b0 = true then d 2 else 0) + (if b3 a.b0 = true then d 3 else 0)) -
          (d 0 + d 1 + d 2 + d 3) := by ring
      rw [hlin]; exact mul_mul_le_max (by positivity) (by exact_mod_cast hmu0) (hm 0)
    · rw [inactive_mu_zero hact, zero_mul, zero_mul]
      exact mul_nonneg hlam (mul_nonneg (hm 0) (le_max_left _ _))
  have hL1 : ((if a.a1 == m0 && a.b1 == m0 then (0 : ℤ) else a.mu1 : ℤ) : ℚ) * m 1 *
      (((if b1 a.a1 then (1 : ℚ) else 0) + (if b1 a.b1 then 1 else 0) - 1) * d 1 +
       ((if b2 a.a1 then 1 else 0) + (if b2 a.b1 then 1 else 0) - 1) * d 2 +
       ((if b3 a.a1 then 1 else 0) + (if b3 a.b1 then 1 else 0) - 1) * d 3) ≤
      (a.lam : ℚ) * (m 1 * max 0
        ((∑ u ∈ A1, d u) + (∑ v ∈ B1, d v) - ∑ u : Fin 4, if (1 : Fin 4) ≤ u then d u else 0)) := by
    by_cases hact : act1 = true
    · have hnz : ¬ (a.a1 == m0 && a.b1 == m0) = true := by
        simp only [act1, Bool.not_eq_true', Bool.or_eq_false_iff] at hact; simp [hact.2]
      have hlay := hact1_sub hact
      have ha0 : b0 a.a1 = false := by simpa [lay1] using hlay.1
      have hb0 : b0 a.b1 = false := by simpa [lay1] using hlay.2.1
      simp only [hnz, ↓reduceIte, A1, B1, hact, sum_maskToFinset, ha0, hb0, Bool.false_eq_true,
        zero_add, hs1, bool_sub_mul]
      have hlin : ((if b1 a.a1 = true then d 1 else 0) + (if b1 a.b1 = true then d 1 else 0) - d 1 +
          ((if b2 a.a1 = true then d 2 else 0) + (if b2 a.b1 = true then d 2 else 0) - d 2) +
          ((if b3 a.a1 = true then d 3 else 0) + (if b3 a.b1 = true then d 3 else 0) - d 3)) =
          ((if b1 a.a1 = true then d 1 else 0) + (if b2 a.a1 = true then d 2 else 0) +
           (if b3 a.a1 = true then d 3 else 0)) +
          ((if b1 a.b1 = true then d 1 else 0) + (if b2 a.b1 = true then d 2 else 0) +
           (if b3 a.b1 = true then d 3 else 0)) - (d 1 + d 2 + d 3) := by ring
      rw [hlin]; exact mul_mul_le_max (by positivity) (by exact_mod_cast hmu1) (hm 1)
    · rw [inactive_mu_zero hact, zero_mul, zero_mul]
      exact mul_nonneg hlam (mul_nonneg (hm 1) (le_max_left _ _))
  have hL2 : ((if a.a2 == m0 && a.b2 == m0 then (0 : ℤ) else a.mu2 : ℤ) : ℚ) * m 2 *
      (((if b2 a.a2 then (1 : ℚ) else 0) + (if b2 a.b2 then 1 else 0) - 1) * d 2 +
       ((if b3 a.a2 then 1 else 0) + (if b3 a.b2 then 1 else 0) - 1) * d 3) ≤
      (a.lam : ℚ) * (m 2 * max 0
        ((∑ u ∈ A2, d u) + (∑ v ∈ B2, d v) - ∑ u : Fin 4, if (2 : Fin 4) ≤ u then d u else 0)) := by
    by_cases hact : act2 = true
    · have hnz : ¬ (a.a2 == m0 && a.b2 == m0) = true := by
        simp only [act2, Bool.not_eq_true', Bool.or_eq_false_iff] at hact; simp [hact.2]
      have hlay := hact2_sub hact
      have ha01 : b0 a.a2 = false ∧ b1 a.a2 = false := by simpa [lay2] using hlay.1
      have hb01 : b0 a.b2 = false ∧ b1 a.b2 = false := by simpa [lay2] using hlay.2.1
      simp only [hnz, ↓reduceIte, A2, B2, hact, sum_maskToFinset, ha01.1, ha01.2, hb01.1, hb01.2,
        Bool.false_eq_true, zero_add, hs2, bool_sub_mul]
      have hlin : ((if b2 a.a2 = true then d 2 else 0) + (if b2 a.b2 = true then d 2 else 0) - d 2 +
          ((if b3 a.a2 = true then d 3 else 0) + (if b3 a.b2 = true then d 3 else 0) - d 3)) =
          ((if b2 a.a2 = true then d 2 else 0) + (if b3 a.a2 = true then d 3 else 0)) +
          ((if b2 a.b2 = true then d 2 else 0) + (if b3 a.b2 = true then d 3 else 0)) -
          (d 2 + d 3) := by ring
      rw [hlin]; exact mul_mul_le_max (by positivity) (by exact_mod_cast hmu2) (hm 2)
    · rw [inactive_mu_zero hact, zero_mul, zero_mul]
      exact mul_nonneg hlam (mul_nonneg (hm 2) (le_max_left _ _))
  have hL3 : ((if a.a3 == m0 && a.b3 == m0 then (0 : ℤ) else a.mu3 : ℤ) : ℚ) * m 3 *
      (((if b3 a.a3 then (1 : ℚ) else 0) + (if b3 a.b3 then 1 else 0) - 1) * d 3) ≤
      (a.lam : ℚ) * (m 3 * max 0
        ((∑ u ∈ A3, d u) + (∑ v ∈ B3, d v) - ∑ u : Fin 4, if (3 : Fin 4) ≤ u then d u else 0)) := by
    by_cases hact : act3 = true
    · have hnz : ¬ (a.a3 == m0 && a.b3 == m0) = true := by
        simp only [act3, Bool.not_eq_true', Bool.or_eq_false_iff] at hact; simp [hact.2]
      have hlay := hact3_sub hact
      have ha012 : (b0 a.a3 = false ∧ b1 a.a3 = false) ∧ b2 a.a3 = false := by
        simpa [lay3] using hlay.1
      have hb012 : (b0 a.b3 = false ∧ b1 a.b3 = false) ∧ b2 a.b3 = false := by
        simpa [lay3] using hlay.2.1
      simp only [hnz, ↓reduceIte, A3, B3, hact, sum_maskToFinset, ha012.1.1, ha012.1.2, ha012.2,
        hb012.1.1, hb012.1.2, hb012.2, Bool.false_eq_true, zero_add, hs3, bool_sub_mul]
      exact mul_mul_le_max (by positivity) (by exact_mod_cast hmu3) (hm 3)
    · rw [inactive_mu_zero hact, zero_mul, zero_mul]
      exact mul_nonneg hlam (mul_nonneg (hm 3) (le_max_left _ _))
  change (a.lam : ℚ) *
      (m 0 * max 0 ((∑ u ∈ A0, d u) + (∑ v ∈ B0, d v) -
          ∑ u : Fin 4, if (0 : Fin 4) ≤ u then d u else 0) +
       m 1 * max 0 ((∑ u ∈ A1, d u) + (∑ v ∈ B1, d v) -
          ∑ u : Fin 4, if (1 : Fin 4) ≤ u then d u else 0) +
       m 2 * max 0 ((∑ u ∈ A2, d u) + (∑ v ∈ B2, d v) -
          ∑ u : Fin 4, if (2 : Fin 4) ≤ u then d u else 0) +
       m 3 * max 0 ((∑ u ∈ A3, d u) + (∑ v ∈ B3, d v) -
          ∑ u : Fin 4, if (3 : Fin 4) ≤ u then d u else 0)) ≤ _ at hT5_mul
  linarith only [hT5_mul, hL0, hL1, hL2, hL3]

private lemma checkAtomsAcc_sound (d m : Fin 4 → ℚ) (hd : ∀ u, 0 < d u) (hm : ∀ t, 0 ≤ m t)
    (hrect : ∀ a b : ℚ, 0 ≤ a → 0 ≤ b →
      ∑ t : Fin 4, m t * rectG (∑ u : Fin 4, if t ≤ u then d u else 0) a b ≤ a * b)
    (f : Form) :
    ∀ (as : List Atom6)
      (w00 w01 w02 w03 w11 w12 w13 w22 w23 w33 : ℕ)
      (c00 c01 c02 c03 c11 c12 c13 c22 c23 c33 : ℤ),
      ((c00 : ℚ) * (m 0 * d 0) + (c01 : ℚ) * (m 0 * d 1) +
       (c02 : ℚ) * (m 0 * d 2) + (c03 : ℚ) * (m 0 * d 3) +
       (c11 : ℚ) * (m 1 * d 1) + (c12 : ℚ) * (m 1 * d 2) + (c13 : ℚ) * (m 1 * d 3) +
       (c22 : ℚ) * (m 2 * d 2) + (c23 : ℚ) * (m 2 * d 3) + (c33 : ℚ) * (m 3 * d 3) ≤
       (w00 : ℚ) * (d 0 * d 0) + (w01 : ℚ) * (d 0 * d 1) +
       (w02 : ℚ) * (d 0 * d 2) + (w03 : ℚ) * (d 0 * d 3) +
       (w11 : ℚ) * (d 1 * d 1) + (w12 : ℚ) * (d 1 * d 2) + (w13 : ℚ) * (d 1 * d 3) +
       (w22 : ℚ) * (d 2 * d 2) + (w23 : ℚ) * (d 2 * d 3) + (w33 : ℚ) * (d 3 * d 3)) →
      checkAtomsAcc f as w00 w01 w02 w03 w11 w12 w13 w22 w23 w33
        c00 c01 c02 c03 c11 c12 c13 c22 c23 c33 = true →
      0 ≤ evalForm f d m := by
  intro as
  induction as with
  | nil =>
    intro w00 w01 w02 w03 w11 w12 w13 w22 w23 w33 c00 c01 c02 c03 c11 c12 c13 c22 c23 c33 hinv hchk
    unfold checkAtomsAcc at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hw00, hw01⟩, hw02⟩, hw03⟩, hw11⟩, hw12⟩, hw13⟩, hw22⟩,
      hw23⟩, hw33⟩, hc00⟩, hc01⟩, hc02⟩, hc03⟩, hc11⟩, hc12⟩, hc13⟩, hc22⟩, hc23⟩, hc33⟩
    have q00 : (w00 : ℚ) ≤ 6 * (f.w00 : ℚ) := by exact_mod_cast hw00
    have q01 : (w01 : ℚ) ≤ 6 * (f.w01 : ℚ) := by exact_mod_cast hw01
    have q02 : (w02 : ℚ) ≤ 6 * (f.w02 : ℚ) := by exact_mod_cast hw02
    have q03 : (w03 : ℚ) ≤ 6 * (f.w03 : ℚ) := by exact_mod_cast hw03
    have q11 : (w11 : ℚ) ≤ 6 * (f.w11 : ℚ) := by exact_mod_cast hw11
    have q12 : (w12 : ℚ) ≤ 6 * (f.w12 : ℚ) := by exact_mod_cast hw12
    have q13 : (w13 : ℚ) ≤ 6 * (f.w13 : ℚ) := by exact_mod_cast hw13
    have q22 : (w22 : ℚ) ≤ 6 * (f.w22 : ℚ) := by exact_mod_cast hw22
    have q23 : (w23 : ℚ) ≤ 6 * (f.w23 : ℚ) := by exact_mod_cast hw23
    have q33 : (w33 : ℚ) ≤ 6 * (f.w33 : ℚ) := by exact_mod_cast hw33
    have r00 : 6 * (f.c00 : ℚ) ≤ (c00 : ℚ) := by exact_mod_cast hc00
    have r01 : 6 * (f.c01 : ℚ) ≤ (c01 : ℚ) := by exact_mod_cast hc01
    have r02 : 6 * (f.c02 : ℚ) ≤ (c02 : ℚ) := by exact_mod_cast hc02
    have r03 : 6 * (f.c03 : ℚ) ≤ (c03 : ℚ) := by exact_mod_cast hc03
    have r11 : 6 * (f.c11 : ℚ) ≤ (c11 : ℚ) := by exact_mod_cast hc11
    have r12 : 6 * (f.c12 : ℚ) ≤ (c12 : ℚ) := by exact_mod_cast hc12
    have r13 : 6 * (f.c13 : ℚ) ≤ (c13 : ℚ) := by exact_mod_cast hc13
    have r22 : 6 * (f.c22 : ℚ) ≤ (c22 : ℚ) := by exact_mod_cast hc22
    have r23 : 6 * (f.c23 : ℚ) ≤ (c23 : ℚ) := by exact_mod_cast hc23
    have r33 : 6 * (f.c33 : ℚ) ≤ (c33 : ℚ) := by exact_mod_cast hc33
    have hd0 := le_of_lt (hd 0); have hd1 := le_of_lt (hd 1)
    have hd2 := le_of_lt (hd 2); have hd3 := le_of_lt (hd 3)
    have hq_le : (w00 : ℚ) * (d 0 * d 0) + (w01 : ℚ) * (d 0 * d 1) +
        (w02 : ℚ) * (d 0 * d 2) + (w03 : ℚ) * (d 0 * d 3) +
        (w11 : ℚ) * (d 1 * d 1) + (w12 : ℚ) * (d 1 * d 2) + (w13 : ℚ) * (d 1 * d 3) +
        (w22 : ℚ) * (d 2 * d 2) + (w23 : ℚ) * (d 2 * d 3) +
        (w33 : ℚ) * (d 3 * d 3) ≤ 6 * quadPart f d := by
      unfold quadPart
      have p00 := mul_le_mul_of_nonneg_right q00 (mul_nonneg hd0 hd0)
      have p01 := mul_le_mul_of_nonneg_right q01 (mul_nonneg hd0 hd1)
      have p02 := mul_le_mul_of_nonneg_right q02 (mul_nonneg hd0 hd2)
      have p03 := mul_le_mul_of_nonneg_right q03 (mul_nonneg hd0 hd3)
      have p11 := mul_le_mul_of_nonneg_right q11 (mul_nonneg hd1 hd1)
      have p12 := mul_le_mul_of_nonneg_right q12 (mul_nonneg hd1 hd2)
      have p13 := mul_le_mul_of_nonneg_right q13 (mul_nonneg hd1 hd3)
      have p22 := mul_le_mul_of_nonneg_right q22 (mul_nonneg hd2 hd2)
      have p23 := mul_le_mul_of_nonneg_right q23 (mul_nonneg hd2 hd3)
      have p33 := mul_le_mul_of_nonneg_right q33 (mul_nonneg hd3 hd3)
      linarith only [p00, p01, p02, p03, p11, p12, p13, p22, p23, p33]
    have hl_le : 6 * linPart f d m ≤
        (c00 : ℚ) * (m 0 * d 0) + (c01 : ℚ) * (m 0 * d 1) +
        (c02 : ℚ) * (m 0 * d 2) + (c03 : ℚ) * (m 0 * d 3) +
        (c11 : ℚ) * (m 1 * d 1) + (c12 : ℚ) * (m 1 * d 2) + (c13 : ℚ) * (m 1 * d 3) +
        (c22 : ℚ) * (m 2 * d 2) + (c23 : ℚ) * (m 2 * d 3) + (c33 : ℚ) * (m 3 * d 3) := by
      unfold linPart
      have p00 := mul_le_mul_of_nonneg_right r00 (mul_nonneg (hm 0) hd0)
      have p01 := mul_le_mul_of_nonneg_right r01 (mul_nonneg (hm 0) hd1)
      have p02 := mul_le_mul_of_nonneg_right r02 (mul_nonneg (hm 0) hd2)
      have p03 := mul_le_mul_of_nonneg_right r03 (mul_nonneg (hm 0) hd3)
      have p11 := mul_le_mul_of_nonneg_right r11 (mul_nonneg (hm 1) hd1)
      have p12 := mul_le_mul_of_nonneg_right r12 (mul_nonneg (hm 1) hd2)
      have p13 := mul_le_mul_of_nonneg_right r13 (mul_nonneg (hm 1) hd3)
      have p22 := mul_le_mul_of_nonneg_right r22 (mul_nonneg (hm 2) hd2)
      have p23 := mul_le_mul_of_nonneg_right r23 (mul_nonneg (hm 2) hd3)
      have p33 := mul_le_mul_of_nonneg_right r33 (mul_nonneg (hm 3) hd3)
      linarith only [p00, p01, p02, p03, p11, p12, p13, p22, p23, p33]
    unfold evalForm
    linarith only [hinv, hq_le, hl_le]
  | cons a rest ih =>
    intro w00 w01 w02 w03 w11 w12 w13 w22 w23 w33 c00 c01 c02 c03 c11 c12 c13 c22 c23 c33 hinv hchk
    unfold checkAtomsAcc at hchk
    split at hchk
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨⟨⟨⟨⟨⟨hmu0, hmu1⟩, hmu2⟩, hmu3⟩, hok0⟩, hok1⟩, hok2⟩, hok3⟩
      have hatom := atom6_sound d m hd hm hrect a hmu0 hmu1 hmu2 hmu3 hok0 hok1 hok2 hok3
      apply ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hchk
      dsimp only at hatom ⊢
      let m0i : ℤ := if a.a0 == m0 && a.b0 == m0 then 0 else a.mu0
      let m1i : ℤ := if a.a1 == m0 && a.b1 == m0 then 0 else a.mu1
      let m2i : ℤ := if a.a2 == m0 && a.b2 == m0 then 0 else a.mu2
      let m3i : ℤ := if a.a3 == m0 && a.b3 == m0 then 0 else a.mu3
      have hlin_eq :
          ((addMu m0i (b0 a.a0) (b0 a.b0) c00 : ℤ) : ℚ) * (m 0 * d 0) +
          ((addMu m0i (b1 a.a0) (b1 a.b0) c01 : ℤ) : ℚ) * (m 0 * d 1) +
          ((addMu m0i (b2 a.a0) (b2 a.b0) c02 : ℤ) : ℚ) * (m 0 * d 2) +
          ((addMu m0i (b3 a.a0) (b3 a.b0) c03 : ℤ) : ℚ) * (m 0 * d 3) +
          ((addMu m1i (b1 a.a1) (b1 a.b1) c11 : ℤ) : ℚ) * (m 1 * d 1) +
          ((addMu m1i (b2 a.a1) (b2 a.b1) c12 : ℤ) : ℚ) * (m 1 * d 2) +
          ((addMu m1i (b3 a.a1) (b3 a.b1) c13 : ℤ) : ℚ) * (m 1 * d 3) +
          ((addMu m2i (b2 a.a2) (b2 a.b2) c22 : ℤ) : ℚ) * (m 2 * d 2) +
          ((addMu m2i (b3 a.a2) (b3 a.b2) c23 : ℤ) : ℚ) * (m 2 * d 3) +
          ((addMu m3i (b3 a.a3) (b3 a.b3) c33 : ℤ) : ℚ) * (m 3 * d 3) =
          ((c00 : ℚ) * (m 0 * d 0) + (c01 : ℚ) * (m 0 * d 1) +
           (c02 : ℚ) * (m 0 * d 2) + (c03 : ℚ) * (m 0 * d 3) +
           (c11 : ℚ) * (m 1 * d 1) + (c12 : ℚ) * (m 1 * d 2) + (c13 : ℚ) * (m 1 * d 3) +
           (c22 : ℚ) * (m 2 * d 2) + (c23 : ℚ) * (m 2 * d 3) + (c33 : ℚ) * (m 3 * d 3)) +
          ((m0i : ℚ) * m 0 *
             (((if b0 a.a0 then (1 : ℚ) else 0) + (if b0 a.b0 then 1 else 0) - 1) * d 0 +
              ((if b1 a.a0 then 1 else 0) + (if b1 a.b0 then 1 else 0) - 1) * d 1 +
              ((if b2 a.a0 then 1 else 0) + (if b2 a.b0 then 1 else 0) - 1) * d 2 +
              ((if b3 a.a0 then 1 else 0) + (if b3 a.b0 then 1 else 0) - 1) * d 3) +
           (m1i : ℚ) * m 1 *
             (((if b1 a.a1 then (1 : ℚ) else 0) + (if b1 a.b1 then 1 else 0) - 1) * d 1 +
              ((if b2 a.a1 then 1 else 0) + (if b2 a.b1 then 1 else 0) - 1) * d 2 +
              ((if b3 a.a1 then 1 else 0) + (if b3 a.b1 then 1 else 0) - 1) * d 3) +
           (m2i : ℚ) * m 2 *
             (((if b2 a.a2 then (1 : ℚ) else 0) + (if b2 a.b2 then 1 else 0) - 1) * d 2 +
              ((if b3 a.a2 then 1 else 0) + (if b3 a.b2 then 1 else 0) - 1) * d 3) +
           (m3i : ℚ) * m 3 *
             (((if b3 a.a3 then (1 : ℚ) else 0) + (if b3 a.b3 then 1 else 0) - 1) * d 3)) := by
        simp only [addMu_cast]; ring
      have hquad_eq :
          ((w00 + a.lam * n0 a.r0 : ℕ) : ℚ) * (d 0 * d 0) +
          ((w01 + a.lam * (n1 a.r0 + n0 a.r1) : ℕ) : ℚ) * (d 0 * d 1) +
          ((w02 + a.lam * (n2 a.r0 + n0 a.r2) : ℕ) : ℚ) * (d 0 * d 2) +
          ((w03 + a.lam * (n3 a.r0 + n0 a.r3) : ℕ) : ℚ) * (d 0 * d 3) +
          ((w11 + a.lam * n1 a.r1 : ℕ) : ℚ) * (d 1 * d 1) +
          ((w12 + a.lam * (n2 a.r1 + n1 a.r2) : ℕ) : ℚ) * (d 1 * d 2) +
          ((w13 + a.lam * (n3 a.r1 + n1 a.r3) : ℕ) : ℚ) * (d 1 * d 3) +
          ((w22 + a.lam * n2 a.r2 : ℕ) : ℚ) * (d 2 * d 2) +
          ((w23 + a.lam * (n3 a.r2 + n2 a.r3) : ℕ) : ℚ) * (d 2 * d 3) +
          ((w33 + a.lam * n3 a.r3 : ℕ) : ℚ) * (d 3 * d 3) =
          ((w00 : ℚ) * (d 0 * d 0) + (w01 : ℚ) * (d 0 * d 1) +
           (w02 : ℚ) * (d 0 * d 2) + (w03 : ℚ) * (d 0 * d 3) +
           (w11 : ℚ) * (d 1 * d 1) + (w12 : ℚ) * (d 1 * d 2) + (w13 : ℚ) * (d 1 * d 3) +
           (w22 : ℚ) * (d 2 * d 2) + (w23 : ℚ) * (d 2 * d 3) + (w33 : ℚ) * (d 3 * d 3)) +
          (a.lam : ℚ) * (
            (n0 a.r0 : ℚ) * (d 0 * d 0) + ((n1 a.r0 : ℚ) + n0 a.r1) * (d 0 * d 1) +
            ((n2 a.r0 : ℚ) + n0 a.r2) * (d 0 * d 2) + ((n3 a.r0 : ℚ) + n0 a.r3) * (d 0 * d 3) +
            (n1 a.r1 : ℚ) * (d 1 * d 1) + ((n2 a.r1 : ℚ) + n1 a.r2) * (d 1 * d 2) +
            ((n3 a.r1 : ℚ) + n1 a.r3) * (d 1 * d 3) + (n2 a.r2 : ℚ) * (d 2 * d 2) +
            ((n3 a.r2 : ℚ) + n2 a.r3) * (d 2 * d 3) + (n3 a.r3 : ℚ) * (d 3 * d 3)) := by
        push_cast; ring
      rw [hlin_eq, hquad_eq]
      linarith only [hinv, hatom]
    · simp at hchk

theorem checkAtoms_sound (d m : Fin 4 → ℚ) (hd : ∀ u, 0 < d u) (hm : ∀ t, 0 ≤ m t)
    (hrect : ∀ a b : ℚ, 0 ≤ a → 0 ≤ b →
      ∑ t : Fin 4, m t * rectG (∑ u : Fin 4, if t ≤ u then d u else 0) a b ≤ a * b)
    (f : Form) (as : List Atom6) (h : checkAtoms f as = true) :
    0 ≤ evalForm f d m := by
  apply checkAtomsAcc_sound d m hd hm hrect f as 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 _ h
  simp

/-! ### Part 2: Soundness of the 32 Continuous-Rectangle Sub-Cone Checker -/

/-- Every linear inequality `h ∈ ineqs` evaluates nonnegatively at `d`. -/
def evalIneqsNonneg (ineqs : List Vec4) (d : Fin 4 → ℚ) : Prop :=
  ∀ h ∈ ineqs, 0 ≤ evalVec4 h d

private lemma linCombVec4_ge (d : Fin 4 → ℚ) :
    ∀ (ys : List ℕ) (hs : List Vec4) (acc : Vec4),
      ys.length = hs.length → evalIneqsNonneg hs d →
      evalVec4 acc d ≤ evalVec4 (linCombVec4 ys hs acc) d := by
  intro ys
  induction ys with
  | nil =>
    intro hs acc hlen _
    cases hs with
    | nil => exact le_rfl
    | cons _ _ => simp at hlen
  | cons y ys ih =>
    intro hs acc hlen hnn
    cases hs with
    | nil => simp at hlen
    | cons h hs =>
      unfold linCombVec4
      have hlen' : ys.length = hs.length := by simpa using hlen
      have hnn' : evalIneqsNonneg hs d := fun x hx => hnn x (List.mem_cons_of_mem h hx)
      have hstep := ih hs
        ⟨acc.v0 + (y : ℤ) * h.v0, acc.v1 + (y : ℤ) * h.v1,
         acc.v2 + (y : ℤ) * h.v2, acc.v3 + (y : ℤ) * h.v3⟩ hlen' hnn'
      have hinc : evalVec4 ⟨acc.v0 + (y : ℤ) * h.v0, acc.v1 + (y : ℤ) * h.v1,
          acc.v2 + (y : ℤ) * h.v2, acc.v3 + (y : ℤ) * h.v3⟩ d =
          evalVec4 acc d + (y : ℚ) * evalVec4 h d := by
        unfold evalVec4; push_cast; ring
      have hyh : 0 ≤ (y : ℚ) * evalVec4 h d :=
        mul_nonneg (Nat.cast_nonneg y) (hnn h List.mem_cons_self)
      linarith only [hstep, hinc, hyh]

private lemma checkSubCert_sound (d : Fin 4 → ℚ) (hd : ∀ u, 0 < d u)
    (ineqs : List Vec4) (diff : Vec4) (sc : SubCert)
    (hnn : evalIneqsNonneg ineqs d) (hchk : checkSubCert ineqs diff sc = true) :
    0 ≤ evalVec4 diff d := by
  unfold checkSubCert at hchk
  by_cases hlen : sc.ys.length = ineqs.length
  · have hne : (sc.ys.length != ineqs.length) = false := by simp [hlen]
    simp only [hne, Bool.false_eq_true, ↓reduceIte] at hchk
    have hge := linCombVec4_ge d sc.ys ineqs Vec4.zero hlen hnn
    rw [evalVec4_zero] at hge
    set acc := linCombVec4 sc.ys ineqs Vec4.zero
    cases hemp : sc.isEmpty
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
      have q0 : (acc.v0 : ℚ) ≤ 60 * (diff.v0 : ℚ) := by exact_mod_cast hchk.1.1.1
      have q1 : (acc.v1 : ℚ) ≤ 60 * (diff.v1 : ℚ) := by exact_mod_cast hchk.1.1.2
      have q2 : (acc.v2 : ℚ) ≤ 60 * (diff.v2 : ℚ) := by exact_mod_cast hchk.1.2
      have q3 : (acc.v3 : ℚ) ≤ 60 * (diff.v3 : ℚ) := by exact_mod_cast hchk.2
      have h0 := mul_le_mul_of_nonneg_right q0 (le_of_lt (hd 0))
      have h1 := mul_le_mul_of_nonneg_right q1 (le_of_lt (hd 1))
      have h2 := mul_le_mul_of_nonneg_right q2 (le_of_lt (hd 2))
      have h3 := mul_le_mul_of_nonneg_right q3 (le_of_lt (hd 3))
      unfold evalVec4 at hge ⊢
      linarith only [hge, h0, h1, h2, h3]
    · simp only [hemp, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
      have q0 : (acc.v0 : ℚ) < 0 := by exact_mod_cast hchk.1.1.1
      have q1 : (acc.v1 : ℚ) < 0 := by exact_mod_cast hchk.1.1.2
      have q2 : (acc.v2 : ℚ) < 0 := by exact_mod_cast hchk.1.2
      have q3 : (acc.v3 : ℚ) < 0 := by exact_mod_cast hchk.2
      have hlt0 := mul_neg_of_neg_of_pos q0 (hd 0)
      have hlt1 := mul_neg_of_neg_of_pos q1 (hd 1)
      have hlt2 := mul_neg_of_neg_of_pos q2 (hd 2)
      have hlt3 := mul_neg_of_neg_of_pos q3 (hd 3)
      unfold evalVec4 at hge
      linarith only [hge, hlt0, hlt1, hlt2, hlt3]
  · have hne : (sc.ys.length != ineqs.length) = true := by simp [hlen]
    simp [hne] at hchk

private lemma pieceOf_exhaustive (d : Fin 4 → ℚ) (st a b : Vec4)
    (hS : 0 ≤ evalVec4 st d) (hA : 0 ≤ evalVec4 a d) (hB : 0 ≤ evalVec4 b d) :
    ∃ p : ℕ, p < 5 ∧
      evalVec4 (pieceOf st a b p).1 d = rectG (evalVec4 st d) (evalVec4 a d) (evalVec4 b d) ∧
      evalIneqsNonneg (pieceOf st a b p).2 d := by
  obtain ⟨S, hS_eq⟩ : ∃ S : ℚ, S = evalVec4 st d := ⟨_, rfl⟩
  obtain ⟨A, hA_eq⟩ : ∃ A : ℚ, A = evalVec4 a d := ⟨_, rfl⟩
  obtain ⟨B, hB_eq⟩ : ∃ B : ℚ, B = evalVec4 b d := ⟨_, rfl⟩
  rw [← hS_eq] at hS ⊢; rw [← hA_eq] at hA ⊢; rw [← hB_eq] at hB ⊢
  by_cases h0 : A + B ≤ S
  · refine ⟨0, by omega, ?_, ?_⟩
    · simp only [pieceOf, evalVec4_zero]
      unfold rectG
      have h1 : min A S ≤ A := min_le_left _ _
      have h2 : min B S ≤ B := min_le_left _ _
      exact (max_eq_left (by linarith only [h0, h1, h2])).symm
    · intro h hh
      simp only [pieceOf, List.mem_singleton] at hh
      subst hh; rw [evalVec4_sub, evalVec4_add, ← hS_eq, ← hA_eq, ← hB_eq]; linarith only [h0]
  · push Not at h0
    let L3 := A + B - S
    have hrect_eq : rectG S A B = min (min S A) (min B L3) := by
      unfold rectG
      rcases le_total A S with hAS | hSA <;> rcases le_total B S with hBS | hSB
      · rw [min_eq_left hAS, min_eq_left hBS, max_eq_right (by linarith only [h0])]
        rw [min_eq_right hAS, min_eq_right (show L3 ≤ B by dsimp [L3]; linarith only [hAS]),
            min_eq_right (show L3 ≤ A by dsimp [L3]; linarith only [hBS])]
      · rw [min_eq_left hAS, min_eq_right hSB, add_sub_cancel_right, max_eq_right hA]
        rw [min_eq_right hAS, min_eq_left
          (le_min (by linarith only [hAS, hSB]) (show A ≤ L3 by dsimp [L3]; linarith only [hSB]))]
      · rw [min_eq_right hSA, min_eq_left hBS, add_sub_cancel_left, max_eq_right hB]
        rw [min_eq_left hSA, min_eq_left (show B ≤ L3 by dsimp [L3]; linarith only [hSA]),
          min_eq_right hBS]
      · rw [min_eq_right hSA, min_eq_right hSB, add_sub_cancel_right, max_eq_right hS]
        rw [min_eq_left hSA, min_eq_left
          (le_min hSB (show S ≤ L3 by dsimp [L3]; linarith only [hSA, hSB]))]
    rcases le_total (min S A) (min B L3) with h01 | h23
    · rcases le_total S A with hL0 | hL1
      · refine ⟨1, by omega, ?_, ?_⟩
        · rw [hrect_eq, min_eq_left h01, min_eq_left hL0]; exact hS_eq.symm
        · intro h hh; simp only [pieceOf, List.mem_cons, List.not_mem_nil, or_false] at hh
          have h02 : S ≤ B := le_trans (le_trans (le_min le_rfl hL0) h01) (min_le_left _ _)
          have h03 : S ≤ L3 := le_trans (le_trans (le_min le_rfl hL0) h01) (min_le_right _ _)
          rcases hh with rfl | rfl | rfl | rfl
          · rw [evalVec4_sub, ← hS_eq, ← hA_eq]; linarith only [hL0]
          · rw [evalVec4_sub, ← hS_eq, ← hB_eq]; linarith only [h02]
          · rw [evalVec4_sub, evalVec4_sub, evalVec4_add, ← hS_eq, ← hA_eq, ← hB_eq]
            dsimp [L3] at h03; linarith only [h03]
          · rw [← hS_eq]; exact hS
      · refine ⟨2, by omega, ?_, ?_⟩
        · rw [hrect_eq, min_eq_left h01, min_eq_right hL1]; exact hA_eq.symm
        · intro h hh; simp only [pieceOf, List.mem_cons, List.not_mem_nil, or_false] at hh
          have h12 : A ≤ B := le_trans (le_trans (le_min hL1 le_rfl) h01) (min_le_left _ _)
          have h13 : A ≤ L3 := le_trans (le_trans (le_min hL1 le_rfl) h01) (min_le_right _ _)
          rcases hh with rfl | rfl | rfl | rfl
          · rw [evalVec4_sub, ← hS_eq, ← hA_eq]; linarith only [hL1]
          · rw [evalVec4_sub, ← hA_eq, ← hB_eq]; linarith only [h12]
          · rw [evalVec4_sub, evalVec4_sub, evalVec4_add, ← hS_eq, ← hA_eq, ← hB_eq]
            dsimp [L3] at h13; linarith only [h13]
          · rw [← hA_eq]; exact hA
    · rcases le_total B L3 with hL2 | hL3
      · refine ⟨3, by omega, ?_, ?_⟩
        · rw [hrect_eq, min_eq_right h23, min_eq_left hL2]; exact hB_eq.symm
        · intro h hh; simp only [pieceOf, List.mem_cons, List.not_mem_nil, or_false] at hh
          have h20 : B ≤ S := le_trans (le_trans (le_min le_rfl hL2) h23) (min_le_left _ _)
          have h21 : B ≤ A := le_trans (le_trans (le_min le_rfl hL2) h23) (min_le_right _ _)
          rcases hh with rfl | rfl | rfl | rfl
          · rw [evalVec4_sub, ← hS_eq, ← hB_eq]; linarith only [h20]
          · rw [evalVec4_sub, ← hA_eq, ← hB_eq]; linarith only [h21]
          · rw [evalVec4_sub, evalVec4_sub, evalVec4_add, ← hS_eq, ← hA_eq, ← hB_eq]
            dsimp [L3] at hL2; linarith only [hL2]
          · rw [← hB_eq]; exact hB
      · refine ⟨4, by omega, ?_, ?_⟩
        · rw [hrect_eq, min_eq_right h23, min_eq_right hL3]
          simp only [pieceOf, evalVec4_sub, evalVec4_add, ← hS_eq, ← hA_eq, ← hB_eq]; rfl
        · intro h hh; simp only [pieceOf, List.mem_cons, List.not_mem_nil, or_false] at hh
          have h30 : L3 ≤ S := le_trans (le_trans (le_min hL3 le_rfl) h23) (min_le_left _ _)
          have h31 : L3 ≤ A := le_trans (le_trans (le_min hL3 le_rfl) h23) (min_le_right _ _)
          rcases hh with rfl | rfl | rfl | rfl
          · rw [evalVec4_sub, evalVec4_sub, evalVec4_add, ← hS_eq, ← hA_eq, ← hB_eq]
            dsimp [L3] at h30; linarith only [h30]
          · rw [evalVec4_sub, evalVec4_sub, evalVec4_add, ← hS_eq, ← hA_eq, ← hB_eq]
            dsimp [L3] at h31; linarith only [h31]
          · rw [evalVec4_sub, evalVec4_sub, evalVec4_add, ← hS_eq, ← hA_eq, ← hB_eq]
            dsimp [L3] at hL3; linarith only [hL3]
          · rw [evalVec4_sub, evalVec4_add, ← hS_eq, ← hA_eq, ← hB_eq]; linarith only [h0]

private lemma checkLayer25_go_sound (d : Fin 4 → ℚ) (hd : ∀ u, 0 < d u)
    (cone : RectCone) (t : ℕ) (target : Vec4) (p1 p2 : ℕ) (hp1 : p1 < 5) (hp2 : p2 < 5)
    (hc : evalIneqsNonneg cone.coneIneqs d)
    (hc1 : evalIneqsNonneg (pieceOf (sVec t) cone.r1.a cone.r1.b p1).2 d)
    (hc2 : evalIneqsNonneg (pieceOf (sVec t) cone.r2.a cone.r2.b p2).2 d) :
    ∀ (idx : ℕ) (certs : List SubCert),
      idx ≤ p1 * 5 + p2 →
      checkLayer25.go cone target (sVec t) idx certs = true →
      evalVec4 target d ≤
        (cone.r1.w : ℚ) * evalVec4 (pieceOf (sVec t) cone.r1.a cone.r1.b p1).1 d +
        (cone.r2.w : ℚ) * evalVec4 (pieceOf (sVec t) cone.r2.a cone.r2.b p2).1 d := by
  intro idx certs
  induction certs generalizing idx with
  | nil =>
    intro hle hchk
    unfold checkLayer25.go at hchk
    simp only [beq_iff_eq] at hchk
    omega
  | cons sc rest ih =>
    intro hle hchk
    unfold checkLayer25.go at hchk
    split at hchk
    · simp at hchk
    · rename_i hlt
      dsimp only at hchk
      split at hchk
      · rename_i hsc
        by_cases heq : idx = p1 * 5 + p2
        · subst heq
          have hdiv : (p1 * 5 + p2) / 5 = p1 := by omega
          have hmod : (p1 * 5 + p2) % 5 = p2 := by omega
          rw [hdiv, hmod] at hsc
          have hnn : evalIneqsNonneg
              (cone.coneIneqs ++ (pieceOf (sVec t) cone.r1.a cone.r1.b p1).2 ++
              (pieceOf (sVec t) cone.r2.a cone.r2.b p2).2) d := by
            intro h hh
            simp only [List.mem_append] at hh
            rcases hh with (hh | hh) | hh
            · exact hc h hh
            · exact hc1 h hh
            · exact hc2 h hh
          have hdiff := checkSubCert_sound d hd _ _ sc hnn hsc
          rw [evalVec4_sub, evalVec4_add, evalVec4_scale, evalVec4_scale] at hdiff
          push_cast at hdiff
          linarith only [hdiff]
        · exact ih (idx + 1) (by omega) hchk
      · simp at hchk

private lemma checkLayer25_sound (d : Fin 4 → ℚ) (hd : ∀ u, 0 < d u)
    (cone : RectCone) (t : Fin 4) (target : Vec4) (certs : List SubCert)
    (hc : evalIneqsNonneg cone.coneIneqs d)
    (ha1 : 0 ≤ evalVec4 cone.r1.a d) (hb1 : 0 ≤ evalVec4 cone.r1.b d)
    (ha2 : 0 ≤ evalVec4 cone.r2.a d) (hb2 : 0 ≤ evalVec4 cone.r2.b d)
    (hchk : checkLayer25 cone t.val target certs = true) :
    evalVec4 target d ≤
      (cone.r1.w : ℚ) *
        rectG (evalVec4 (sVec t.val) d) (evalVec4 cone.r1.a d) (evalVec4 cone.r1.b d) +
      (cone.r2.w : ℚ) *
        rectG (evalVec4 (sVec t.val) d) (evalVec4 cone.r2.a d) (evalVec4 cone.r2.b d) := by
  have hS : 0 ≤ evalVec4 (sVec t.val) d := by
    rw [evalVec4_sVec]
    exact Finset.sum_nonneg fun u _ => by split_ifs <;> linarith [hd u]
  obtain ⟨p1, hp1, hv1, hc1⟩ := pieceOf_exhaustive d (sVec t.val) cone.r1.a cone.r1.b hS ha1 hb1
  obtain ⟨p2, hp2, hv2, hc2⟩ := pieceOf_exhaustive d (sVec t.val) cone.r2.a cone.r2.b hS ha2 hb2
  have hres := checkLayer25_go_sound d hd cone t.val target p1 p2 hp1 hp2 hc hc1 hc2 0 certs
    (Nat.zero_le _) hchk
  rwa [hv1, hv2] at hres

private lemma checkConeArea_sound (d : Fin 4 → ℚ) (f : Form) (cone : RectCone)
    (hchk : checkConeArea f cone = true) :
    (cone.r1.w : ℚ) * (evalVec4 cone.r1.a d * evalVec4 cone.r1.b d) +
    (cone.r2.w : ℚ) * (evalVec4 cone.r2.a d * evalVec4 cone.r2.b d) = quadPart f d := by
  unfold checkConeArea at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h00, h01⟩, h02⟩, h03⟩, h11⟩, h12⟩, h13⟩, h22⟩, h23⟩, h33⟩
  set q := Form.add (quadProd cone.r1.w cone.r1.a cone.r1.b)
    (quadProd cone.r2.w cone.r2.a cone.r2.b)
  have hq : quadPart q d = quadPart f d := by
    unfold quadPart; rw [h00, h01, h02, h03, h11, h12, h13, h22, h23, h33]
  have hq2 : quadPart q d =
      quadPart (quadProd cone.r1.w cone.r1.a cone.r1.b) d +
      quadPart (quadProd cone.r2.w cone.r2.a cone.r2.b) d := by
    dsimp [q]; unfold quadPart Form.add; push_cast; ring
  rw [← hq, hq2, quadPart_quadProd, quadPart_quadProd]
  push_cast; ring

private lemma checkRectCone_sound (d m : Fin 4 → ℚ) (hd : ∀ u, 0 < d u) (hm : ∀ t, 0 ≤ m t)
    (hrect : ∀ a b : ℚ, 0 ≤ a → 0 ≤ b →
      ∑ t : Fin 4, m t * rectG (∑ u : Fin 4, if t ≤ u then d u else 0) a b ≤ a * b)
    (f : Form) (cone : RectCone) (layers : List (List SubCert))
    (hc : evalIneqsNonneg cone.coneIneqs d)
    (ha1 : 0 ≤ evalVec4 cone.r1.a d) (hb1 : 0 ≤ evalVec4 cone.r1.b d)
    (ha2 : 0 ≤ evalVec4 cone.r2.a d) (hb2 : 0 ≤ evalVec4 cone.r2.b d)
    (hchk : checkRectCone f cone layers = true) :
    0 ≤ evalForm f d m := by
  unfold checkRectCone at hchk
  cases harea_t : checkConeArea f cone
  · rw [harea_t] at hchk; simp at hchk
  · rw [harea_t] at hchk; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    rcases layers with _ | ⟨l0, _ | ⟨l1, _ | ⟨l2, _ | ⟨l3, _ | _⟩⟩⟩⟩ <;> try (simp at hchk; done)
    simp only [Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨⟨hl0, hl1⟩, hl2⟩, hl3⟩
    have hlayer : ∀ t : Fin 4,
        evalVec4 (formLayerVec f t.val) d ≤
          (cone.r1.w : ℚ) * rectG (∑ u : Fin 4, if t ≤ u then d u else 0)
            (evalVec4 cone.r1.a d) (evalVec4 cone.r1.b d) +
          (cone.r2.w : ℚ) * rectG (∑ u : Fin 4, if t ≤ u then d u else 0)
            (evalVec4 cone.r2.a d) (evalVec4 cone.r2.b d) := by
      intro t
      rw [← evalVec4_sVec t d]
      match t with
      | ⟨0, _⟩ => exact checkLayer25_sound d hd cone 0 _ l0 hc ha1 hb1 ha2 hb2 hl0
      | ⟨1, _⟩ => exact checkLayer25_sound d hd cone 1 _ l1 hc ha1 hb1 ha2 hb2 hl1
      | ⟨2, _⟩ => exact checkLayer25_sound d hd cone 2 _ l2 hc ha1 hb1 ha2 hb2 hl2
      | ⟨3, _⟩ => exact checkLayer25_sound d hd cone 3 _ l3 hc ha1 hb1 ha2 hb2 hl3
    have hr1 := hrect (evalVec4 cone.r1.a d) (evalVec4 cone.r1.b d) ha1 hb1
    have hr2 := hrect (evalVec4 cone.r2.a d) (evalVec4 cone.r2.b d) ha2 hb2
    have hsum : linPart f d m ≤ quadPart f d := by
      rw [linPart_eq_sum_formLayerVec, ← checkConeArea_sound d f cone harea_t]
      calc ∑ t : Fin 4, m t * evalVec4 (formLayerVec f t.val) d
          ≤ ∑ t : Fin 4, m t *
              ((cone.r1.w : ℚ) * rectG (∑ u : Fin 4, if t ≤ u then d u else 0)
                 (evalVec4 cone.r1.a d) (evalVec4 cone.r1.b d) +
               (cone.r2.w : ℚ) * rectG (∑ u : Fin 4, if t ≤ u then d u else 0)
                 (evalVec4 cone.r2.a d) (evalVec4 cone.r2.b d)) :=
            Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hlayer t) (hm t)
        _ = (cone.r1.w : ℚ) * (∑ t : Fin 4, m t * rectG (∑ u : Fin 4, if t ≤ u then d u else 0)
              (evalVec4 cone.r1.a d) (evalVec4 cone.r1.b d)) +
            (cone.r2.w : ℚ) * (∑ t : Fin 4, m t * rectG (∑ u : Fin 4, if t ≤ u then d u else 0)
              (evalVec4 cone.r2.a d) (evalVec4 cone.r2.b d)) := by
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1 <;> refine Finset.sum_congr rfl fun t _ => by ring
        _ ≤ (cone.r1.w : ℚ) * (evalVec4 cone.r1.a d * evalVec4 cone.r1.b d) +
            (cone.r2.w : ℚ) * (evalVec4 cone.r2.a d * evalVec4 cone.r2.b d) := by
            have h1 := mul_le_mul_of_nonneg_left hr1 (Nat.cast_nonneg cone.r1.w)
            have h2 := mul_le_mul_of_nonneg_left hr2 (Nat.cast_nonneg cone.r2.w)
            linarith only [h1, h2]
    unfold evalForm; linarith only [hsum]

private lemma evalVec4_eVec_pos (d : Fin 4 → ℚ) (hd : ∀ u, 0 < d u) (i : ℕ) :
    0 < evalVec4 (eVec i) d := by
  match i with
  | 0 => unfold evalVec4 eVec; simpa using hd 0
  | 1 => unfold evalVec4 eVec; simpa using hd 1
  | 2 => unfold evalVec4 eVec; simpa using hd 2
  | _ + 3 => unfold evalVec4 eVec; simpa using hd 3

private lemma evalVec4_s1_sub_eVec_nonneg (d : Fin 4 → ℚ) (hd : ∀ u, 0 < d u) (i : ℕ) :
    0 ≤ evalVec4 (Vec4.sub (sVec 0) (eVec i)) d := by
  rw [evalVec4_sub]
  have hs0 : evalVec4 (sVec 0) d = d 0 + d 1 + d 2 + d 3 := by
    unfold evalVec4 sVec; simp
  rw [hs0]
  match i with
  | 0 => unfold evalVec4 eVec; simp; linarith [hd 1, hd 2, hd 3]
  | 1 => unfold evalVec4 eVec; simp; linarith [hd 0, hd 2, hd 3]
  | 2 => unfold evalVec4 eVec; simp; linarith [hd 0, hd 1, hd 3]
  | _ + 3 => unfold evalVec4 eVec; simp; linarith [hd 0, hd 1, hd 2]

private lemma familyCones_cover_and_nonneg (d : Fin 4 → ℚ) (hd : ∀ u, 0 < d u)
    (isSq2 : Bool) (xi yi zi : ℕ) :
    ∃ cone ∈ familyCones isSq2 xi yi zi,
      evalIneqsNonneg cone.coneIneqs d ∧
      0 ≤ evalVec4 cone.r1.a d ∧ 0 ≤ evalVec4 cone.r1.b d ∧
      0 ≤ evalVec4 cone.r2.a d ∧ 0 ≤ evalVec4 cone.r2.b d := by
  have hx := le_of_lt (evalVec4_eVec_pos d hd xi)
  have hy := le_of_lt (evalVec4_eVec_pos d hd yi)
  have hz := le_of_lt (evalVec4_eVec_pos d hd zi)
  have hd0 := le_of_lt (evalVec4_eVec_pos d hd 0)
  have hs2 : 0 ≤ evalVec4 (sVec 1) d := by
    unfold evalVec4 sVec; simp; linarith [hd 1, hd 2, hd 3]
  have hs1z := evalVec4_s1_sub_eVec_nonneg d hd zi
  cases isSq2
  · -- Family II (`isSq2 = false`, 2 cones)
    by_cases h : evalVec4 (eVec 0) d ≤ evalVec4 (eVec yi) d + evalVec4 (eVec zi) d
    · refine ⟨_, List.mem_cons_self, ?_, ?_, ?_, ?_, ?_⟩
      · intro v hv; simp only [List.mem_singleton] at hv; subst hv
        rw [evalVec4_sub, evalVec4_add]; linarith only [h]
      · rw [evalVec4_add]; linarith only [hx, hy]
      · rw [evalVec4_add]; linarith only [hx, hy]
      · exact hx
      · rw [evalVec4_add, evalVec4_scale]; push_cast; linarith only [hd0, hx]
    · push Not at h
      refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_, ?_, ?_, ?_, ?_⟩
      · intro v hv; simp only [List.mem_singleton] at hv; subst hv
        rw [evalVec4_sub, evalVec4_add]; linarith only [h]
      · exact hx
      · exact hs1z
      · exact hy
      · exact hy
  · -- Family I (`isSq2 = true`, 3 cones)
    by_cases h1 : evalVec4 (eVec yi) d ≤ evalVec4 (eVec zi) d
    · refine ⟨_, List.mem_cons_self, ?_, hx, hs2, hy, hy⟩
      intro v hv; simp only [List.mem_singleton] at hv; subst hv
      rw [evalVec4_sub]; linarith only [h1]
    · push Not at h1
      by_cases h2 :
          evalVec4 (eVec xi) d + evalVec4 (eVec yi) d ≤ evalVec4 (eVec 0) d + evalVec4 (eVec zi) d
      · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_, hx, hs2, hy, hy⟩
        intro v hv; simp only [List.mem_singleton] at hv; subst hv
        rw [evalVec4_sub, evalVec4_add, evalVec4_add]; linarith only [h2]
      · push Not at h2
        refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
          ?_, ?_, ?_, hx, ?_⟩
        · intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl
          · rw [evalVec4_sub]; linarith only [h1]
          · rw [evalVec4_sub, evalVec4_add, evalVec4_add]; linarith only [h2]
        · rw [evalVec4_add]; linarith only [hx, hy]
        · rw [evalVec4_add]; linarith only [hx, hy]
        · rw [evalVec4_add, evalVec4_scale]; push_cast; linarith only [hx, hz]

private lemma checkRectBranch_go_sound (d m : Fin 4 → ℚ) (hd : ∀ u, 0 < d u) (hm : ∀ t, 0 ≤ m t)
    (hrect : ∀ a b : ℚ, 0 ≤ a → 0 ≤ b →
      ∑ t : Fin 4, m t * rectG (∑ u : Fin 4, if t ≤ u then d u else 0) a b ≤ a * b)
    (f : Form) :
    ∀ (cones : List RectCone) (coneCerts : List (List (List SubCert))),
      checkRectBranch.go f cones coneCerts = true →
      ∀ cone ∈ cones,
        evalIneqsNonneg cone.coneIneqs d →
        0 ≤ evalVec4 cone.r1.a d → 0 ≤ evalVec4 cone.r1.b d →
        0 ≤ evalVec4 cone.r2.a d → 0 ≤ evalVec4 cone.r2.b d →
        0 ≤ evalForm f d m := by
  intro cones
  induction cones with
  | nil => intro _ _ cone hmem; simp at hmem
  | cons c cs ih =>
    intro coneCerts hchk cone hmem hc ha1 hb1 ha2 hb2
    cases coneCerts with
    | nil => unfold checkRectBranch.go at hchk; simp at hchk
    | cons l ls =>
      unfold checkRectBranch.go at hchk
      split at hchk
      · rename_i hc_ok
        rcases List.mem_cons.mp hmem with rfl | hrest
        · exact checkRectCone_sound d m hd hm hrect f cone l hc ha1 hb1 ha2 hb2 hc_ok
        · exact ih ls hchk cone hrest hc ha1 hb1 ha2 hb2
      · simp at hchk

theorem checkRectBranch_sound (d m : Fin 4 → ℚ) (hd : ∀ u, 0 < d u) (hm : ∀ t, 0 ≤ m t)
    (hrect : ∀ a b : ℚ, 0 ≤ a → 0 ≤ b →
      ∑ t : Fin 4, m t * rectG (∑ u : Fin 4, if t ≤ u then d u else 0) a b ≤ a * b)
    (f : Form) (isSq2 : Bool) (xi yi zi : ℕ) (coneCerts : List (List (List SubCert)))
    (hchk : checkRectBranch f isSq2 xi yi zi coneCerts = true) :
    0 ≤ evalForm f d m := by
  obtain ⟨cone, hmem, hc, ha1, hb1, ha2, hb2⟩ := familyCones_cover_and_nonneg d hd isSq2 xi yi zi
  exact checkRectBranch_go_sound d m hd hm hrect f _ coneCerts hchk cone hmem hc ha1 hb1 ha2 hb2

end WidePartitionQ4.Cert

end

end Papers.wide_partition_q4
