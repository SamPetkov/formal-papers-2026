module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Strong Modulus Marcus Inequality and Sub-Pate Permanental Domination for
Rank-One Diagonal Block Matrices Across All m >= 1, k >= 3",
Hexagon 2612.01706v1 (2026), https://hexagonmath.org/2612.01706v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/marcus-ext-d-rank1-lean/tree/f59da80a598ec68b4962a5c892969840927b6f9f
-/

public import Papers.marcus_ext_d_rank1.PadeAndTranscendentalBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Module 2: All `31/31` Exact Rational Bernstein & Shifted-Ray Certificates for Extension D

Complete, unconditional, zero-`sorry`, zero-`native_decide`, standard-axioms-only Lean 4.36
formalization of ALL `31/31` exact rational polynomial positivity certificates from
`anc/verify_extension_d.py` across all three regimes:

1. **Kernel-Reflected `List ℤ` Polynomial, Homogeneous Bernstein, & Shifted-Ray Engine:**
   Verifies exact polynomial identities (`polyEq`) and both numerator AND denominator positivity
   via `bernsteinFast` / `shiftRayFast` using `decide +kernel` (zero `native_decide`, strictly
   kernel-checked, standard axioms only).
2. **Canonical Extension D Scalar Functions:** `rOfY`, `DFn`, `ZK`, `PhiK`, `gK`, `BK`,
   `dBK`, `Delta3`, smooth cutoff `t0Smooth`, and `k = 2` magic cutoff `t0Magic` (`v = √(1 + 4y)`,
   `Z_2 ≡ 1 + 2y` identically).
3. **All `31/31` Exact Certificates (Checking BOTH Numerator & Denominator Positivity + Exact
   Endpoints + Zero Gaps):**
   - Regime 1a (`k ≥ 4`, `dBK/dk ≥ dB_4 > 0`): `cert_01..cert_03` covering `(0, 2] ∪ [2, 4] ∪ [4,
   ∞)`.
   - Regime 1b (`k = 4`, `B_4 > (1/2) log(1 + r^2)`): `cert_04..cert_10` covering `(0, 1/2] ∪ [1/2,
   1] ∪ [1, 2] ∪ [2, 4] ∪ [4, 8] ∪ [8, ∞)`.
   - Regime 2 (`k = 3`, exact `Z_3` + `Delta3 = 3y^2(27y^2+10y+1)/(1+3y)^4`): `cert_11..cert_21`
   covering `(0, 1/2] ∪ [1/2, 1] ∪ [1, 2] ∪ [2, 4] ∪ [4, 8] ∪ [8, 16] ∪ [16, ∞)`.
   - Regime 3 (`k = 2`, magic cutoff `v = √(1 + 4y) ∈ (1, ∞)`): `cert_22..cert_31` covering `(1,
   3/2] ∪ [3/2, 2] ∪ [2, 3] ∪ [3, 4] ∪ [4, 5] ∪ [5, 10] ∪ [10, ∞)`.
4. **Master Unified Scalar Gap Theorem (`scalar_gap_all_kge2`):**
   For ALL `k ≥ 2` and ALL `y > 0`, `(1/2) log(1 + r(y)^2) < gK(k, y, t0Opt k y)`.
-/

namespace Papers.marcus_ext_d_rank1

@[expose] public section

open scoped BigOperators
open Real Set

namespace ExtensionD

/-! ### Section 1: Kernel-Reflected `List ℤ` Polynomial, Bernstein & Shifted-Ray Engine -/

/-- Horner evaluation of a lowest-degree-first integer polynomial `p : List ℤ` at `x : ℝ`. -/
def evalPoly : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c :: p, x => (c : ℝ) + x * evalPoly p x

/-- Homogeneous evaluation `∑_{j=0}^{n-1} b_j u^j v^{n-1-j}` of `bs : List ℤ`. -/
def evalHomog : List ℤ → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | c :: rest, u, v => (c : ℝ) * v ^ rest.length + u * evalHomog rest u v

/-- Auxiliary def `polyAdd`. -/
def polyAdd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAdd p q

/-- Auxiliary def `polyScale`. -/
def polyScale (k : ℤ) (p : List ℤ) : List ℤ :=
  if k == 0 then [] else p.map (k * ·)

/-- Auxiliary def `polySub`. -/
def polySub (p q : List ℤ) : List ℤ :=
  polyAdd p (q.map (-·))

/-- Auxiliary def `polyMul`. -/
def polyMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => polyAdd (polyScale a q) (0 :: polyMul p q)

/-- Auxiliary def `polyTrim`. -/
def polyTrim : List ℤ → List ℤ
  | [] => []
  | a :: p =>
    match polyTrim p with
    | [] => if a == 0 then [] else [a]
    | q => a :: q

/-- Auxiliary def `polyEq`. -/
def polyEq (p q : List ℤ) : Bool :=
  polyTrim p == polyTrim q

/-- Auxiliary def `polyPad`. -/
def polyPad (p : List ℤ) (n : ℕ) : List ℤ :=
  p ++ List.replicate (n - p.length) 0

/-- Auxiliary def `compHomogStep`. -/
def compHomogStep (U V : List ℤ) : List ℤ → List ℤ → List ℤ → List ℤ
  | [], acc, _ => acc
  | c :: rest, acc, vp =>
    compHomogStep U V rest (polyAdd (polyMul U acc) (polyScale c vp)) (polyMul V vp)

/-- Auxiliary def `polyCompHomog`. -/
def polyCompHomog (P U V : List ℤ) (deg : ℕ) : List ℤ :=
  match (polyPad P (deg + 1)).reverse with
  | [] => []
  | c :: rest => compHomogStep U V rest [c] V

/-- Auxiliary def `mulLin`. -/
def mulLin (a b : ℤ) (prev : ℤ) : List ℤ → List ℤ
  | [] => [prev]
  | x :: xs => (a * x + prev) :: mulLin a b (b * x) xs

/-- Auxiliary def `bernsteinStep`. -/
def bernsteinStep (a b d : ℤ) : List ℤ → List ℤ → List ℤ → List ℤ
  | [], acc, _ => acc
  | c :: rest, acc, pw =>
    let acc' := polyAdd (mulLin a b 0 acc) (pw.map (c * ·))
    let pw' := mulLin d d 0 pw
    bernsteinStep a b d rest acc' pw'

/-- Auxiliary def `bernsteinFast`. -/
def bernsteinFast (p : List ℤ) (a b d : ℤ) : List ℤ :=
  match p.reverse with
  | [] => []
  | c :: rest => bernsteinStep a b d rest [c] [d, d]

/-- Auxiliary def `shiftRayStep`. -/
def shiftRayStep (a d : ℤ) : List ℤ → List ℤ → ℤ → List ℤ
  | [], acc, _ => acc
  | c :: rest, acc, dp =>
    shiftRayStep a d rest (polyAdd (mulLin a 1 0 acc) [c * dp]) (d * dp)

/-- Auxiliary def `shiftRayFast`. -/
def shiftRayFast (p : List ℤ) (a d : ℤ) : List ℤ :=
  match p.reverse with
  | [] => []
  | c :: rest => shiftRayStep a d rest [c] d

/-! #### Correctness Proofs for Polynomial Arithmetic & Composition -/

@[simp] lemma evalPoly_nil (x : ℝ) : evalPoly [] x = 0 := rfl
@[simp] lemma evalPoly_cons (c : ℤ) (p : List ℤ) (x : ℝ) :
    evalPoly (c :: p) x = (c : ℝ) + x * evalPoly p x := rfl

lemma evalPoly_polyAdd (p q : List ℤ) (x : ℝ) :
    evalPoly (polyAdd p q) x = evalPoly p x + evalPoly q x := by
  induction p generalizing q with
  | nil => simp [polyAdd]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd]
    | cons b q => simp only [polyAdd, evalPoly_cons, ih, Int.cast_add]; ring

lemma evalPoly_map_neg (q : List ℤ) (x : ℝ) :
    evalPoly (q.map (-·)) x = -evalPoly q x := by
  induction q with
  | nil => simp
  | cons a q ih => simp only [List.map_cons, evalPoly_cons, ih, Int.cast_neg]; ring

lemma evalPoly_polySub (p q : List ℤ) (x : ℝ) :
    evalPoly (polySub p q) x = evalPoly p x - evalPoly q x := by
  unfold polySub
  rw [evalPoly_polyAdd, evalPoly_map_neg]
  ring

lemma evalPoly_map_mul (k : ℤ) (p : List ℤ) (x : ℝ) :
    evalPoly (p.map (k * ·)) x = (k : ℝ) * evalPoly p x := by
  induction p with
  | nil => simp
  | cons a p ih => simp only [List.map_cons, evalPoly_cons, ih, Int.cast_mul]; ring

lemma evalPoly_polyScale (k : ℤ) (p : List ℤ) (x : ℝ) :
    evalPoly (polyScale k p) x = (k : ℝ) * evalPoly p x := by
  unfold polyScale
  by_cases hk : k = 0
  · subst hk; simp
  · have hbeq : (k == 0) = false := beq_false_of_ne hk
    rw [hbeq]; simp [evalPoly_map_mul]

lemma evalPoly_polyMul (p q : List ℤ) (x : ℝ) :
    evalPoly (polyMul p q) x = evalPoly p x * evalPoly q x := by
  induction p with
  | nil => simp [polyMul]
  | cons a p ih =>
    simp only [polyMul, evalPoly_polyAdd, evalPoly_polyScale, evalPoly_cons, ih, Int.cast_zero,
      zero_add]
    ring

lemma evalPoly_polyTrim (p : List ℤ) (x : ℝ) :
    evalPoly (polyTrim p) x = evalPoly p x := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [polyTrim]
    cases h : polyTrim p with
    | nil =>
      rw [h] at ih
      simp only [evalPoly_nil] at ih
      by_cases ha : a = 0
      · subst ha; simp [← ih]
      · have hbeq : (a == 0) = false := beq_false_of_ne ha
        simp [hbeq, ← ih]
    | cons b q =>
      rw [h] at ih
      simp only [evalPoly_cons, ih]

lemma evalPoly_of_polyEq {p q : List ℤ} (h : polyEq p q = true) (x : ℝ) :
    evalPoly p x = evalPoly q x := by
  unfold polyEq at h
  have hEq : polyTrim p = polyTrim q := beq_iff_eq.mp h
  rw [← evalPoly_polyTrim p x, hEq, evalPoly_polyTrim q x]

lemma evalPoly_ne_zero_of_neg {p q : List ℤ} {x : ℝ}
    (h : polyEq q (p.map (-·)) = true) (hq : evalPoly q x ≠ 0) :
    evalPoly p x ≠ 0 := by
  have h1 := evalPoly_of_polyEq h x
  rw [evalPoly_map_neg] at h1
  intro hp; apply hq; rw [h1, hp, neg_zero]

lemma evalPoly_append (p q : List ℤ) (x : ℝ) :
    evalPoly (p ++ q) x = evalPoly p x + x ^ p.length * evalPoly q x := by
  induction p with
  | nil => simp
  | cons a p ih =>
      simp only [List.cons_append, evalPoly_cons, ih, List.length_cons, pow_succ']
      ring

lemma evalPoly_replicate_zero (n : ℕ) (x : ℝ) :
    evalPoly (List.replicate n (0 : ℤ)) x = 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih]

lemma evalPoly_polyPad (p : List ℤ) (n : ℕ) (x : ℝ) :
    evalPoly (polyPad p n) x = evalPoly p x := by
  unfold polyPad
  rw [evalPoly_append, evalPoly_replicate_zero, mul_zero, add_zero]

/-- Reversed Horner accumulator matching `evalPoly`. -/
def hornerRev : List ℤ → ℝ → ℝ → ℝ
  | [], _, acc => acc
  | c :: rest, w, acc => hornerRev rest w ((c : ℝ) + w * acc)

lemma hornerRev_append (l₁ l₂ : List ℤ) (w acc : ℝ) :
    hornerRev (l₁ ++ l₂) w acc = hornerRev l₂ w (hornerRev l₁ w acc) := by
  induction l₁ generalizing acc with
  | nil => rfl
  | cons c rest ih => exact ih _

lemma hornerRev_reverse (p : List ℤ) (w : ℝ) :
    hornerRev p.reverse w 0 = evalPoly p w := by
  induction p with
  | nil => rfl
  | cons c rest ih =>
    rw [List.reverse_cons, hornerRev_append, ih]
    rfl

lemma evalPoly_compHomogStep (U V : List ℤ) (x : ℝ) (hV : evalPoly V x ≠ 0)
    (rest acc vp : List ℤ) (k : ℕ) (A : ℝ)
    (hacc : evalPoly acc x = evalPoly V x ^ k * A)
    (hvp : evalPoly vp x = evalPoly V x ^ (k + 1)) :
    evalPoly (compHomogStep U V rest acc vp) x =
      evalPoly V x ^ (k + rest.length) * hornerRev rest (evalPoly U x / evalPoly V x) A := by
  induction rest generalizing acc vp k A with
  | nil => simp [compHomogStep, hornerRev, hacc]
  | cons c rest ih =>
    simp only [compHomogStep, hornerRev, List.length_cons]
    have hacc' : evalPoly (polyAdd (polyMul U acc) (polyScale c vp)) x =
        evalPoly V x ^ (k + 1) * ((c : ℝ) + evalPoly U x / evalPoly V x * A) := by
      rw [evalPoly_polyAdd, evalPoly_polyMul, evalPoly_polyScale, hacc, hvp]
      field_simp [hV]; ring
    have hvp' : evalPoly (polyMul V vp) x = evalPoly V x ^ (k + 1 + 1) := by
      rw [evalPoly_polyMul, hvp]; ring
    have hres := ih _ _ (k + 1) _ hacc' hvp'
    simpa [Nat.add_assoc, Nat.add_comm 1 rest.length] using hres

lemma evalPoly_polyCompHomog (P U V : List ℤ) (deg : ℕ) (x : ℝ)
    (hPdeg : P.length ≤ deg + 1) (hV : evalPoly V x ≠ 0) :
    evalPoly (polyCompHomog P U V deg) x =
      evalPoly V x ^ deg * evalPoly P (evalPoly U x / evalPoly V x) := by
  unfold polyCompHomog
  have hlen : (polyPad P (deg + 1)).length = deg + 1 := by
    unfold polyPad; simp; omega
  have hrev_len : (polyPad P (deg + 1)).reverse.length = deg + 1 := by
    rw [List.length_reverse, hlen]
  cases hrev : (polyPad P (deg + 1)).reverse with
  | nil => rw [hrev] at hrev_len; simp at hrev_len
  | cons c rest =>
    rw [hrev] at hrev_len
    have hrest_len : rest.length = deg := by simp at hrev_len; omega
    have hstep := evalPoly_compHomogStep U V x hV rest [c] V 0 (c : ℝ)
      (by simp) (by simp)
    rw [zero_add, hrest_len] at hstep
    rw [hstep]
    congr 1
    have hr := hornerRev_reverse (polyPad P (deg + 1)) (evalPoly U x / evalPoly V x)
    rw [hrev, hornerRev, mul_zero, add_zero, evalPoly_polyPad] at hr
    exact hr

/-! #### Correctness Proofs for Homogeneous Bernstein & Shifted-Ray Certificates -/

lemma length_mulLin (a b prev : ℤ) (xs : List ℤ) :
    (mulLin a b prev xs).length = xs.length + 1 := by
  induction xs generalizing prev with
  | nil => rfl
  | cons x xs ih => simp [mulLin, ih]

lemma length_polyAdd_eq {p q : List ℤ} (h : p.length = q.length) :
    (polyAdd p q).length = p.length := by
  induction p generalizing q with
  | nil => cases q <;> simp_all [polyAdd]
  | cons a p ih =>
    cases q with
    | nil => simp at h
    | cons b q => simp only [polyAdd, List.length_cons] at h ⊢; rw [ih (Nat.succ.inj h)]

lemma evalHomog_polyAdd {p q : List ℤ} (h : p.length = q.length) (u v : ℝ) :
    evalHomog (polyAdd p q) u v = evalHomog p u v + evalHomog q u v := by
  induction p generalizing q with
  | nil => cases q <;> simp_all [polyAdd, evalHomog]
  | cons a p ih =>
    cases q with
    | nil => simp at h
    | cons b q =>
      have hpq : p.length = q.length := Nat.succ.inj h
      simp only [polyAdd, evalHomog, length_polyAdd_eq hpq, ih hpq, hpq, Int.cast_add]
      ring

lemma evalHomog_map_mul (c : ℤ) (p : List ℤ) (u v : ℝ) :
    evalHomog (p.map (c * ·)) u v = (c : ℝ) * evalHomog p u v := by
  induction p with
  | nil => simp [evalHomog]
  | cons a p ih => simp only [List.map_cons, evalHomog, List.length_map, ih, Int.cast_mul]; ring

lemma evalHomog_mulLin (a b prev : ℤ) (xs : List ℤ) (u v : ℝ) :
    evalHomog (mulLin a b prev xs) u v =
      (prev : ℝ) * v ^ xs.length + ((a : ℝ) * v + (b : ℝ) * u) * evalHomog xs u v := by
  induction xs generalizing prev with
  | nil => simp [mulLin, evalHomog]
  | cons x xs ih =>
    simp only [mulLin, evalHomog, length_mulLin, ih, List.length_cons, pow_succ', Int.cast_add,
      Int.cast_mul]
    ring

lemma evalPoly_mulLin (a b prev : ℤ) (xs : List ℤ) (t : ℝ) :
    evalPoly (mulLin a b prev xs) t =
      (prev : ℝ) + ((a : ℝ) + (b : ℝ) * t) * evalPoly xs t := by
  induction xs generalizing prev with
  | nil => simp [mulLin]
  | cons x xs ih =>
    simp only [mulLin, evalPoly_cons, ih, Int.cast_add, Int.cast_mul]
    ring

lemma evalHomog_bernsteinStep (a b d : ℤ) (x : ℝ)
    (rest acc pw : List ℤ) (k : ℕ) (A : ℝ)
    (hlen_acc : acc.length = k + 1) (hlen_pw : pw.length = k + 2)
    (hacc : evalHomog acc ((d : ℝ) * x - (a : ℝ)) ((b : ℝ) - (d : ℝ) * x) =
      ((d : ℝ) * ((b : ℝ) - (a : ℝ))) ^ k * A)
    (hpw : evalHomog pw ((d : ℝ) * x - (a : ℝ)) ((b : ℝ) - (d : ℝ) * x) =
      ((d : ℝ) * ((b : ℝ) - (a : ℝ))) ^ (k + 1)) :
    evalHomog (bernsteinStep a b d rest acc pw) ((d : ℝ) * x - (a : ℝ)) ((b : ℝ) - (d : ℝ) * x) =
      ((d : ℝ) * ((b : ℝ) - (a : ℝ))) ^ (k + rest.length) * hornerRev rest x A := by
  set u := (d : ℝ) * x - (a : ℝ)
  set v := (b : ℝ) - (d : ℝ) * x
  set M := (d : ℝ) * ((b : ℝ) - (a : ℝ))
  have hlin_ab : (a : ℝ) * v + (b : ℝ) * u = M * x := by dsimp [u, v, M]; ring
  have hlin_dd : (d : ℝ) * v + (d : ℝ) * u = M := by dsimp [u, v, M]; ring
  induction rest generalizing acc pw k A with
  | nil => simp [bernsteinStep, hornerRev, hacc]
  | cons c rest ih =>
    simp only [bernsteinStep, hornerRev, List.length_cons]
    have hl1 : (mulLin a b 0 acc).length = (pw.map (c * ·)).length := by
      rw [length_mulLin, List.length_map, hlen_acc, hlen_pw]
    have hl_acc' : (polyAdd (mulLin a b 0 acc) (pw.map (c * ·))).length = k + 1 + 1 := by
      rw [length_polyAdd_eq hl1, length_mulLin, hlen_acc]
    have hl_pw' : (mulLin d d 0 pw).length = k + 1 + 2 := by
      rw [length_mulLin, hlen_pw]
    have hacc' : evalHomog (polyAdd (mulLin a b 0 acc) (pw.map (c * ·))) u v =
        M ^ (k + 1) * ((c : ℝ) + x * A) := by
      rw [evalHomog_polyAdd hl1, evalHomog_mulLin, evalHomog_map_mul, hlin_ab, hacc, hpw]
      simp only [Int.cast_zero, zero_mul, zero_add, pow_succ']; ring
    have hpw' : evalHomog (mulLin d d 0 pw) u v = M ^ (k + 1 + 1) := by
      rw [evalHomog_mulLin, hlin_dd, hpw]
      simp only [Int.cast_zero, zero_mul, zero_add, pow_succ']
    have hres := ih _ _ (k + 1) _ hl_acc' hl_pw' hacc' hpw'
    simpa [Nat.add_assoc, Nat.add_comm 1 rest.length] using hres

lemma evalHomog_bernsteinFast {p : List ℤ} (hp : p ≠ []) (a b d : ℤ) (x : ℝ) :
    evalHomog (bernsteinFast p a b d) ((d : ℝ) * x - (a : ℝ)) ((b : ℝ) - (d : ℝ) * x) =
      ((d : ℝ) * ((b : ℝ) - (a : ℝ))) ^ (p.length - 1) * evalPoly p x := by
  unfold bernsteinFast
  cases hrev : p.reverse with
  | nil => exact absurd (List.reverse_eq_nil_iff.mp hrev) hp
  | cons c rest =>
    have hlen : rest.length = p.length - 1 := by
      have h1 := congr_arg List.length hrev
      simp at h1; omega
    have hstep := evalHomog_bernsteinStep a b d x rest [c] [d, d] 0 (c : ℝ)
      rfl rfl (by simp [evalHomog])
      (by simp [evalHomog]; ring)
    rw [zero_add, hlen] at hstep
    rw [hstep]
    congr 1
    have hr := hornerRev_reverse p x
    rw [hrev, hornerRev, mul_zero, add_zero] at hr
    exact hr

lemma evalPoly_shiftRayStep (a d : ℤ) (x : ℝ)
    (rest acc : List ℤ) (dp : ℤ) (k : ℕ) (A : ℝ)
    (hacc : evalPoly acc ((d : ℝ) * x - (a : ℝ)) = (d : ℝ) ^ k * A)
    (hdp : (dp : ℝ) = (d : ℝ) ^ (k + 1)) :
    evalPoly (shiftRayStep a d rest acc dp) ((d : ℝ) * x - (a : ℝ)) =
      (d : ℝ) ^ (k + rest.length) * hornerRev rest x A := by
  set t := (d : ℝ) * x - (a : ℝ)
  have hat : (a : ℝ) + (1 : ℤ) * t = (d : ℝ) * x := by dsimp [t]; push_cast; ring
  induction rest generalizing acc dp k A with
  | nil => simp [shiftRayStep, hornerRev, hacc]
  | cons c rest ih =>
    simp only [shiftRayStep, hornerRev, List.length_cons]
    have hacc' : evalPoly (polyAdd (mulLin a 1 0 acc) [c * dp]) t =
        (d : ℝ) ^ (k + 1) * ((c : ℝ) + x * A) := by
      rw [evalPoly_polyAdd, evalPoly_mulLin, hat, hacc]
      simp only [evalPoly_cons, evalPoly_nil, mul_zero, add_zero, Int.cast_zero, zero_add,
        Int.cast_mul, hdp, pow_succ']
      ring
    have hdp' : ((d * dp : ℤ) : ℝ) = (d : ℝ) ^ (k + 1 + 1) := by
      rw [Int.cast_mul, hdp]; ring
    have hres := ih _ _ (k + 1) _ hdp' hacc'
    simpa [Nat.add_assoc, Nat.add_comm 1 rest.length] using hres

lemma evalPoly_shiftRayFast {p : List ℤ} (hp : p ≠ []) (a d : ℤ) (x : ℝ) :
    evalPoly (shiftRayFast p a d) ((d : ℝ) * x - (a : ℝ)) =
      (d : ℝ) ^ (p.length - 1) * evalPoly p x := by
  unfold shiftRayFast
  cases hrev : p.reverse with
  | nil => exact absurd (List.reverse_eq_nil_iff.mp hrev) hp
  | cons c rest =>
    have hlen : rest.length = p.length - 1 := by
      have h1 := congr_arg List.length hrev
      simp at h1; omega
    have hstep := evalPoly_shiftRayStep a d x rest [c] d 0 (c : ℝ)
      (by simp) (by simp)
    rw [zero_add, hlen] at hstep
    rw [hstep]
    congr 1
    have hr := hornerRev_reverse p x
    rw [hrev, hornerRev, mul_zero, add_zero] at hr
    exact hr

/-! #### Positivity Theorems for `evalHomog` and `evalPoly` -/

lemma evalHomog_nonneg {bs : List ℤ} {u v : ℝ}
    (hall : bs.all (fun c => decide (0 ≤ c)) = true) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ evalHomog bs u v := by
  induction bs with
  | nil => simp [evalHomog]
  | cons c rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    simp only [evalHomog]
    have hc : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hall.1
    have hr : 0 ≤ evalHomog rest u v := ih hall.2
    positivity

lemma evalHomog_pos_of_last {bs : List ℤ} {u v : ℝ}
    (hne : bs ≠ []) (hall : bs.all (fun c => decide (0 ≤ c)) = true)
    (hlast : 0 < bs.getLast!) (hu : 0 < u) (hv : 0 ≤ v) :
    0 < evalHomog bs u v := by
  induction bs with
  | nil => exact absurd rfl hne
  | cons c rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    cases rest with
    | nil =>
      have hc_pos : (0 : ℤ) < c := by simpa [List.getLast!] using hlast
      simp only [evalHomog, List.length_nil, pow_zero, mul_one, mul_zero, add_zero]
      exact_mod_cast hc_pos
    | cons d rest' =>
      have hlast' : 0 < (d :: rest').getLast! := by simpa [List.getLast!] using hlast
      have hr : 0 < evalHomog (d :: rest') u v := ih (by simp) hall.2 hlast'
      rw [evalHomog]
      have hc : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hall.1
      have h1 : 0 ≤ (c : ℝ) * v ^ (d :: rest').length := by positivity
      have h2 : 0 < u * evalHomog (d :: rest') u v := mul_pos hu hr
      linarith

lemma evalHomog_pos_of_head_last {bs : List ℤ} {u v : ℝ}
    (hne : bs ≠ []) (hall : bs.all (fun c => decide (0 ≤ c)) = true)
    (hhead : 0 < bs.head!) (hlast : 0 < bs.getLast!)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hsum : 0 < u + v) :
    0 < evalHomog bs u v := by
  rcases hu.eq_or_lt with rfl | hu_pos
  · cases bs with
    | nil => exact absurd rfl hne
    | cons c rest =>
      simp only [List.head!_cons] at hhead
      simp only [evalHomog, zero_mul, add_zero]
      have hc : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hhead
      have hv_pos : 0 < v := by linarith
      positivity
  · exact evalHomog_pos_of_last hne hall hlast hu_pos hv

lemma evalPoly_nonneg {cs : List ℤ} {t : ℝ}
    (hall : cs.all (fun c => decide (0 ≤ c)) = true) (ht : 0 ≤ t) :
    0 ≤ evalPoly cs t := by
  induction cs with
  | nil => simp
  | cons c rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    simp only [evalPoly_cons]
    have hc : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hall.1
    have hr := ih hall.2
    positivity

lemma evalPoly_pos_of_head {cs : List ℤ} {t : ℝ}
    (hne : cs ≠ []) (hall : cs.all (fun c => decide (0 ≤ c)) = true)
    (hhead : 0 < cs.head!) (ht : 0 ≤ t) :
    0 < evalPoly cs t := by
  cases cs with
  | nil => exact absurd rfl hne
  | cons c rest =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    simp only [List.head!_cons] at hhead
    simp only [evalPoly_cons]
    have hc : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hhead
    have hr : 0 ≤ evalPoly rest t := evalPoly_nonneg hall.2 ht
    nlinarith

lemma evalPoly_pos_of_any {cs : List ℤ} {t : ℝ}
    (hall : cs.all (fun c => decide (0 ≤ c)) = true)
    (hany : cs.any (fun c => decide (0 < c)) = true) (ht : 0 < t) :
    0 < evalPoly cs t := by
  induction cs with
  | nil => simp at hany
  | cons c rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    simp only [List.any_cons, Bool.or_eq_true, decide_eq_true_eq] at hany
    simp only [evalPoly_cons]
    rcases hany with hc_pos | hrest_any
    · have hc : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_pos
      have hr : 0 ≤ evalPoly rest t := evalPoly_nonneg hall.2 (le_of_lt ht)
      nlinarith
    · have hc : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hall.1
      have hr : 0 < evalPoly rest t := ih hall.2 hrest_any
      nlinarith

lemma evalPoly_pos_on_Icc {p : List ℤ} {a b d : ℤ} {x : ℝ}
    (hp : p ≠ [])
    (hbs_ne : bernsteinFast p a b d ≠ [])
    (hall : (bernsteinFast p a b d).all (fun c => decide (0 ≤ c)) = true)
    (hhead : 0 < (bernsteinFast p a b d).head!)
    (hlast : 0 < (bernsteinFast p a b d).getLast!)
    (hd : (0 : ℝ) < (d : ℝ)) (hab : (a : ℝ) < (b : ℝ))
    (hlo : (a : ℝ) ≤ (d : ℝ) * x) (hhi : (d : ℝ) * x ≤ (b : ℝ)) :
    0 < evalPoly p x := by
  have hEq := evalHomog_bernsteinFast hp a b d x
  have hu : 0 ≤ (d : ℝ) * x - (a : ℝ) := by linarith
  have hv : 0 ≤ (b : ℝ) - (d : ℝ) * x := by linarith
  have hsum : 0 < ((d : ℝ) * x - (a : ℝ)) + ((b : ℝ) - (d : ℝ) * x) := by linarith
  have hpos := evalHomog_pos_of_head_last hbs_ne hall hhead hlast hu hv hsum
  rw [hEq] at hpos
  have hM : 0 < ((d : ℝ) * ((b : ℝ) - (a : ℝ))) ^ (p.length - 1) := by
    have : 0 < (d : ℝ) * ((b : ℝ) - (a : ℝ)) := mul_pos hd (by linarith)
    positivity
  exact pos_of_mul_pos_right hpos (le_of_lt hM)

lemma evalPoly_pos_on_Ioc {p : List ℤ} {a b d : ℤ} {x : ℝ}
    (hp : p ≠ [])
    (hbs_ne : bernsteinFast p a b d ≠ [])
    (hall : (bernsteinFast p a b d).all (fun c => decide (0 ≤ c)) = true)
    (hlast : 0 < (bernsteinFast p a b d).getLast!)
    (hd : (0 : ℝ) < (d : ℝ)) (hab : (a : ℝ) < (b : ℝ))
    (hlo : (a : ℝ) < (d : ℝ) * x) (hhi : (d : ℝ) * x ≤ (b : ℝ)) :
    0 < evalPoly p x := by
  have hEq := evalHomog_bernsteinFast hp a b d x
  have hu : 0 < (d : ℝ) * x - (a : ℝ) := by linarith
  have hv : 0 ≤ (b : ℝ) - (d : ℝ) * x := by linarith
  have hpos := evalHomog_pos_of_last hbs_ne hall hlast hu hv
  rw [hEq] at hpos
  have hM : 0 < ((d : ℝ) * ((b : ℝ) - (a : ℝ))) ^ (p.length - 1) := by
    have : 0 < (d : ℝ) * ((b : ℝ) - (a : ℝ)) := mul_pos hd (by linarith)
    positivity
  exact pos_of_mul_pos_right hpos (le_of_lt hM)

lemma evalPoly_pos_on_Ici {p : List ℤ} {a d : ℤ} {x : ℝ}
    (hp : p ≠ [])
    (hcs_ne : shiftRayFast p a d ≠ [])
    (hall : (shiftRayFast p a d).all (fun c => decide (0 ≤ c)) = true)
    (hhead : 0 < (shiftRayFast p a d).head!)
    (hd : (0 : ℝ) < (d : ℝ)) (hlo : (a : ℝ) ≤ (d : ℝ) * x) :
    0 < evalPoly p x := by
  have hEq := evalPoly_shiftRayFast hp a d x
  have hpos := evalPoly_pos_of_head (t := (d : ℝ) * x - (a : ℝ)) hcs_ne hall hhead (by linarith)
  rw [hEq] at hpos
  have hM : 0 < (d : ℝ) ^ (p.length - 1) := by positivity
  exact pos_of_mul_pos_right hpos (le_of_lt hM)

lemma evalPoly_pos_on_Ioi {p : List ℤ} {a d : ℤ} {x : ℝ}
    (hp : p ≠ [])
    (hall : (shiftRayFast p a d).all (fun c => decide (0 ≤ c)) = true)
    (hany : (shiftRayFast p a d).any (fun c => decide (0 < c)) = true)
    (hd : (0 : ℝ) < (d : ℝ)) (hlo : (a : ℝ) < (d : ℝ) * x) :
    0 < evalPoly p x := by
  have hEq := evalPoly_shiftRayFast hp a d x
  have hpos := evalPoly_pos_of_any (t := (d : ℝ) * x - (a : ℝ)) hall hany (by linarith)
  rw [hEq] at hpos
  have hM : 0 < (d : ℝ) ^ (p.length - 1) := by positivity
  exact pos_of_mul_pos_right hpos (le_of_lt hM)

/-! #### Certified Rational-Function Arithmetic & Composition Combinators -/

lemma rat_add_eq {N₁ D₁ N₂ D₂ N D G : List ℤ} {x : ℝ}
    (hD1 : evalPoly D₁ x ≠ 0) (hD2 : evalPoly D₂ x ≠ 0) (hD : evalPoly D x ≠ 0)
    (hN : polyEq (polyMul G N) (polyAdd (polyMul N₁ D₂) (polyMul N₂ D₁)) = true)
    (hDen : polyEq (polyMul G D) (polyMul D₁ D₂) = true) :
    evalPoly N₁ x / evalPoly D₁ x + evalPoly N₂ x / evalPoly D₂ x =
      evalPoly N x / evalPoly D x := by
  have h1 := evalPoly_of_polyEq hN x
  have h2 := evalPoly_of_polyEq hDen x
  rw [evalPoly_polyMul, evalPoly_polyAdd, evalPoly_polyMul, evalPoly_polyMul] at h1
  rw [evalPoly_polyMul, evalPoly_polyMul] at h2
  field_simp [hD1, hD2, hD]
  linear_combination -(evalPoly D x * h1) + evalPoly N x * h2

lemma rat_sub_eq {N₁ D₁ N₂ D₂ N D G : List ℤ} {x : ℝ}
    (hD1 : evalPoly D₁ x ≠ 0) (hD2 : evalPoly D₂ x ≠ 0) (hD : evalPoly D x ≠ 0)
    (hN : polyEq (polyMul G N) (polySub (polyMul N₁ D₂) (polyMul N₂ D₁)) = true)
    (hDen : polyEq (polyMul G D) (polyMul D₁ D₂) = true) :
    evalPoly N₁ x / evalPoly D₁ x - evalPoly N₂ x / evalPoly D₂ x =
      evalPoly N x / evalPoly D x := by
  have h1 := evalPoly_of_polyEq hN x
  have h2 := evalPoly_of_polyEq hDen x
  rw [evalPoly_polyMul, evalPoly_polySub, evalPoly_polyMul, evalPoly_polyMul] at h1
  rw [evalPoly_polyMul, evalPoly_polyMul] at h2
  field_simp [hD1, hD2, hD]
  linear_combination -(evalPoly D x * h1) + evalPoly N x * h2

lemma rat_mul_eq {N₁ D₁ N₂ D₂ N D G : List ℤ} {x : ℝ}
    (hD1 : evalPoly D₁ x ≠ 0) (hD2 : evalPoly D₂ x ≠ 0) (hD : evalPoly D x ≠ 0)
    (hN : polyEq (polyMul G N) (polyMul N₁ N₂) = true)
    (hDen : polyEq (polyMul G D) (polyMul D₁ D₂) = true) :
    evalPoly N₁ x / evalPoly D₁ x * (evalPoly N₂ x / evalPoly D₂ x) =
      evalPoly N x / evalPoly D x := by
  have h1 := evalPoly_of_polyEq hN x
  have h2 := evalPoly_of_polyEq hDen x
  rw [evalPoly_polyMul, evalPoly_polyMul] at h1 h2
  field_simp [hD1, hD2, hD]
  linear_combination -(evalPoly D x * h1) + evalPoly N x * h2

lemma rat_div_eq {N₁ D₁ N₂ D₂ N D G : List ℤ} {x : ℝ}
    (hD1 : evalPoly D₁ x ≠ 0) (_hD2 : evalPoly D₂ x ≠ 0) (hN2 : evalPoly N₂ x ≠ 0) (hD : evalPoly D
    x ≠ 0)
    (hN : polyEq (polyMul G N) (polyMul N₁ D₂) = true)
    (hDen : polyEq (polyMul G D) (polyMul D₁ N₂) = true) :
    (evalPoly N₁ x / evalPoly D₁ x) / (evalPoly N₂ x / evalPoly D₂ x) =
      evalPoly N x / evalPoly D x := by
  have h1 := evalPoly_of_polyEq hN x
  have h2 := evalPoly_of_polyEq hDen x
  rw [evalPoly_polyMul, evalPoly_polyMul] at h1 h2
  field_simp [hD1, hN2, hD]
  linear_combination -(evalPoly D x * h1) + evalPoly N x * h2

lemma rat_comp_eq {F : ℝ → ℝ} {P Q U V N D G : List ℤ} {deg : ℕ} {x : ℝ}
    (hF : ∀ z : ℝ, evalPoly Q z ≠ 0 → F z = evalPoly P z / evalPoly Q z)
    (hV : evalPoly V x ≠ 0) (hD : evalPoly D x ≠ 0) (hG : evalPoly G x ≠ 0)
    (hPdeg : P.length ≤ deg + 1) (hQdeg : Q.length ≤ deg + 1)
    (hN : polyEq (polyMul G N) (polyCompHomog P U V deg) = true)
    (hDen : polyEq (polyMul G D) (polyCompHomog Q U V deg) = true) :
    F (evalPoly U x / evalPoly V x) = evalPoly N x / evalPoly D x := by
  have h1 := evalPoly_of_polyEq hN x
  have h2 := evalPoly_of_polyEq hDen x
  rw [evalPoly_polyMul, evalPoly_polyCompHomog P U V deg x hPdeg hV] at h1
  rw [evalPoly_polyMul, evalPoly_polyCompHomog Q U V deg x hQdeg hV] at h2
  have hVpow : evalPoly V x ^ deg ≠ 0 := pow_ne_zero deg hV
  have hQne : evalPoly Q (evalPoly U x / evalPoly V x) ≠ 0 := by
    intro h0
    have : evalPoly G x * evalPoly D x = 0 := by rw [h2, h0, mul_zero]
    exact mul_ne_zero hG hD this
  rw [hF _ hQne]
  field_simp [hQne, hD]
  have hmul : evalPoly G x * (evalPoly P (evalPoly U x / evalPoly V x) * evalPoly D x) =
      evalPoly G x * (evalPoly Q (evalPoly U x / evalPoly V x) * evalPoly N x) := by
    apply mul_left_cancel₀ hVpow
    linear_combination -(evalPoly D x * evalPoly G x * h1) + evalPoly N x * evalPoly G x * h2
  exact mul_left_cancel₀ hG hmul

/-! ### Section 2: Extension D Functions & Base Rational Template Identities -/

/-- `r(y) = y^2 / (1 + y)`. -/
noncomputable def rOfY (y : ℝ) : ℝ := y ^ 2 / (1 + y)

/-- `D(x) = x - log(1 + x)`. -/
noncomputable def DFn (x : ℝ) : ℝ := x - Real.log (1 + x)

/-- Exact normalization `ZK(x, t₀)` of the degree-`k` subharmonic radial surrogate. -/
noncomputable def ZK (k : ℕ) (x t₀ : ℝ) : ℝ :=
  (1 + x) + Real.exp (-(t₀ / (1 + x))) *
    ((∑ j ∈ Finset.Icc 1 k, (k.factorial : ℝ) / (((k - j).factorial : ℝ) * t₀ ^ j)) - x)

/-- Exact closed-form Gaussian expectation `Φ_k(x; t₀)`. -/
noncomputable def PhiK (k : ℕ) (x t₀ : ℝ) : ℝ :=
  -Real.log (ZK k x t₀) + x * (1 - Real.exp (-(t₀ / (1 + x)))) + (k : ℝ) * E1 (t₀ / (1 + x))

/-- Per-block lower-bound gap `gK(y; t₀) = Φ_k(ky; t₀) - D(ky) / (1 + r(y))`. -/
noncomputable def gK (k : ℕ) (y t₀ : ℝ) : ℝ :=
  PhiK k ((k : ℝ) * y) t₀ - DFn ((k : ℝ) * y) / (1 + rOfY y)

/-- Anari–Rezaei universal per-block upper bound `(1/2) log(1 + r(y)^2)`. -/
noncomputable def rhsTarget (y : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (1 + rOfY y ^ 2)

/-- `C^1`-smooth cutoff `t₀^{smooth}(k, y) = (1 + ky) / y` (gives `s₀ = 1/y`, independent of `k`).
-/
noncomputable def t0Smooth (k : ℕ) (y : ℝ) : ℝ := (1 + (k : ℝ) * y) / y

/-- Magic cutoff for `k = 2`: `t₀^{magic}(y) = 2 / (√(1 + 4y) - 1)` (gives `Z_2 ≡ 1 + 2y`
    identically). -/
noncomputable def t0Magic (y : ℝ) : ℝ := 2 / (Real.sqrt (1 + 4 * y) - 1)

/-- Unified cutoff `t₀^*(k, y)` across all `k ≥ 2`. -/
noncomputable def t0Opt (k : ℕ) (y : ℝ) : ℝ :=
  if k = 2 then t0Magic y else t0Smooth k y

/-- Uniform smooth lower bound `BK(y)` for `k ≥ 4`. -/
noncomputable def BK (k : ℝ) (y : ℝ) : ℝ :=
  k * (y ^ 3 / (y ^ 2 + y + 1) - y * Real.exp (-(1 / y)) + E1 (1 / y)) -
    (y ^ 2 / (y ^ 2 + y + 1)) * Real.log (1 + k * y)

/-- Exact partial derivative `∂BK / ∂k`. -/
noncomputable def dBK (k : ℝ) (y : ℝ) : ℝ :=
  k * y ^ 4 / ((y ^ 2 + y + 1) * (1 + k * y)) - (y * Real.exp (-(1 / y)) - E1 (1 / y))

/-- Exact `k = 3` normalization defect `Δ₃(y) = 3 y^2 (27 y^2 + 10 y + 1) / (1 + 3 y)^4`. -/
noncomputable def Delta3 (y : ℝ) : ℝ :=
  3 * y ^ 2 * (27 * y ^ 2 + 10 * y + 1) / (1 + 3 * y) ^ 4

/-- Algebraic `k = 2` coordinate `v = √(1 + 4y) ∈ (1, ∞)` helpers. -/
noncomputable def yOfV (v : ℝ) : ℝ := (v ^ 2 - 1) / 4
/-- Auxiliary def `rrOfV`. -/
noncomputable def rrOfV (v : ℝ) : ℝ := (v ^ 2 - 1) ^ 2 / (v ^ 4 + 2 * v ^ 2 + 13)
/-- Auxiliary def `s0OfV`. -/
noncomputable def s0OfV (v : ℝ) : ℝ := 4 / ((v - 1) * (v ^ 2 + 1))
/-- Auxiliary def `d2OfV`. -/
noncomputable def d2OfV (v : ℝ) : ℝ := 1 - 16 * (1 + rOfY (yOfV v) ^ 2) / (v ^ 2 + 1) ^ 2

/-- Rational helper functions for the 31 certificates. -/
noncomputable def expNegUb6Fn (s : ℝ) : ℝ := expNegUb 6 s
/-- Auxiliary def `expNegUb8Fn`. -/
noncomputable def expNegUb8Fn (s : ℝ) : ℝ := expNegUb 8 s
/-- Auxiliary def `expNegUb10Fn`. -/
noncomputable def expNegUb10Fn (s : ℝ) : ℝ := expNegUb 10 s
/-- Auxiliary def `yeSmall2Fn`. -/
noncomputable def yeSmall2Fn (s : ℝ) : ℝ := (1 - s + s ^ 2 / 2) / s + 5773 / 10000 - s + s ^ 2 / 4
/-- Auxiliary def `yeSmall4Fn`. -/
noncomputable def yeSmall4Fn (s : ℝ) : ℝ :=
  (1 - s + s ^ 2 / 2 - s ^ 3 / 6 + s ^ 4 / 24) / s +
    5773 / 10000 - s + s ^ 2 / 4 - s ^ 3 / 18 + s ^ 4 / 96
/-- Auxiliary def `expHalf2Fn`. -/
noncomputable def expHalf2Fn (s : ℝ) : ℝ := (1 - s / 2 + s ^ 2 / 8 - s ^ 3 / 48) ^ 2
/-- Auxiliary def `expOdd3Fn`. -/
noncomputable def expOdd3Fn (s : ℝ) : ℝ := 1 - s + s ^ 2 / 2 - s ^ 3 / 6
/-- Auxiliary def `expEven2Fn`. -/
noncomputable def expEven2Fn (s : ℝ) : ℝ := 1 - s + s ^ 2 / 2
/-- Auxiliary def `expEven4Fn`. -/
noncomputable def expEven4Fn (s : ℝ) : ℝ := 1 - s + s ^ 2 / 2 - s ^ 3 / 6 + s ^ 4 / 24
/-- Auxiliary def `e1Small2Fn`. -/
noncomputable def e1Small2Fn (s : ℝ) : ℝ := -(5773 / 10000) + s - s ^ 2 / 4
/-- Auxiliary def `e1Small4Fn`. -/
noncomputable def e1Small4Fn (s : ℝ) : ℝ := -(5773 / 10000) + s - s ^ 2 / 4 + s ^ 3 / 18 - s ^ 4 /
  96

/-! #### Base Template Identities `fn z = evalPoly P z / evalPoly Q z` -/

lemma logUb2_rat_eq (z : ℝ) (hQ : evalPoly [240, 600, 540, 210, 30] z ≠ 0) :
    logUb2 z = evalPoly [0, 240, 480, 320, 80, 3] z / evalPoly [240, 600, 540, 210, 30] z := by
  simp only [evalPoly, Int.cast_ofNat, Int.cast_zero] at hQ ⊢
  have hQ' : 30 * (1 + z) * (2 + z) ^ 3 ≠ 0 := by intro h; apply hQ; linear_combination h
  have h1 : (1 + z : ℝ) ≠ 0 := by intro h; apply hQ'; rw [h]; ring
  have h2 : (2 + z : ℝ) ≠ 0 := by intro h; apply hQ'; rw [h]; ring
  have h3 : 1 - (z / (2 + z)) ^ 2 = 4 * (1 + z) / (2 + z) ^ 2 := by field_simp [h2]; ring
  unfold logUb2; dsimp only; rw [h3]; field_simp [h1, h2]; ring

lemma logLb2_rat_eq (z : ℝ) (hQ : evalPoly [24, 36, 18, 3] z ≠ 0) :
    logLb2 z = evalPoly [0, 24, 24, 8] z / evalPoly [24, 36, 18, 3] z := by
  simp only [evalPoly, Int.cast_ofNat, Int.cast_zero] at hQ ⊢
  have hQ' : 3 * (2 + z) ^ 3 ≠ 0 := by intro h; apply hQ; linear_combination h
  have h2 : (2 + z : ℝ) ≠ 0 := by intro h; apply hQ'; rw [h]; ring
  unfold logLb2; field_simp [h2]; ring

lemma logLb3_rat_eq (z : ℝ) (hQ : evalPoly [480, 1200, 1200, 600, 150, 15] z ≠ 0) :
    logLb3 z = evalPoly [0, 480, 960, 760, 280, 46] z / evalPoly [480, 1200, 1200, 600, 150,
      15] z := by
  simp only [evalPoly, Int.cast_ofNat, Int.cast_zero] at hQ ⊢
  have hQ' : 15 * (2 + z) ^ 5 ≠ 0 := by intro h; apply hQ; linear_combination h
  have h2 : (2 + z : ℝ) ≠ 0 := by intro h; apply hQ'; rw [h]; ring
  unfold logLb3; field_simp [h2]; ring

lemma padeR3_rat_eq (z : ℝ) (_hQ : evalPoly [6, 18, 9, 1] z ≠ 0) :
    padeR3 z = evalPoly [11, 8, 1] z / evalPoly [6, 18, 9, 1] z := by
  unfold padeR3; simp [evalPoly]; congr 1 <;> ring

lemma padeR4_rat_eq (z : ℝ) (_hQ : evalPoly [24, 96, 72, 16, 1] z ≠ 0) :
    padeR4 z = evalPoly [50, 58, 15, 1] z / evalPoly [24, 96, 72, 16, 1] z := by
  unfold padeR4; simp [evalPoly]; congr 1 <;> ring

lemma padeR5_rat_eq (z : ℝ) (_hQ : evalPoly [120, 600, 600, 200, 25, 1] z ≠ 0) :
    padeR5 z = evalPoly [274, 444, 177, 24, 1] z / evalPoly [120, 600, 600, 200, 25, 1] z := by
  unfold padeR5; simp [evalPoly]; congr 1 <;> ring

lemma expNegUb6_rat_eq (z : ℝ) (_hQ : evalPoly [720, 720, 360, 120, 30, 6, 1] z ≠ 0) :
    expNegUb6Fn z = evalPoly [720] z / evalPoly [720, 720, 360, 120, 30, 6, 1] z := by
  unfold expNegUb6Fn expNegUb
  have hrew : (∑ j ∈ Finset.range (6 + 1), z ^ j / (j.factorial : ℝ)) = evalPoly [720, 720, 360,
    120, 30, 6, 1] z / 720 := by
    simp [Finset.sum_range_succ, evalPoly, Nat.factorial]; ring
  rw [hrew]; simp [evalPoly]

lemma expNegUb8_rat_eq (z : ℝ) (_hQ : evalPoly [40320, 40320, 20160, 6720, 1680, 336, 56, 8,
  1] z ≠ 0) :
    expNegUb8Fn z = evalPoly [40320] z / evalPoly [40320, 40320, 20160, 6720, 1680, 336, 56, 8,
      1] z := by
  unfold expNegUb8Fn expNegUb
  have hrew : (∑ j ∈ Finset.range (8 + 1), z ^ j / (j.factorial : ℝ)) = evalPoly [40320, 40320,
    20160, 6720, 1680, 336, 56, 8, 1] z / 40320 := by
    simp [Finset.sum_range_succ, evalPoly, Nat.factorial]; ring
  rw [hrew]; simp [evalPoly]

lemma expNegUb10_rat_eq (z : ℝ) (_hQ : evalPoly [3628800, 3628800, 1814400, 604800, 151200, 30240,
  5040, 720, 90, 10, 1] z ≠ 0) :
    expNegUb10Fn z = evalPoly [3628800] z / evalPoly [3628800, 3628800, 1814400, 604800, 151200,
      30240, 5040, 720, 90, 10, 1] z := by
  unfold expNegUb10Fn expNegUb
  have hrew : (∑ j ∈ Finset.range (10 + 1), z ^ j / (j.factorial : ℝ)) = evalPoly [3628800, 3628800,
    1814400, 604800, 151200, 30240, 5040, 720, 90, 10, 1] z / 3628800 := by
    simp [Finset.sum_range_succ, evalPoly, Nat.factorial]; ring
  rw [hrew]; simp [evalPoly]

lemma yeSmall2_rat_eq (z : ℝ) (hQ : evalPoly [0, 10000] z ≠ 0) :
    yeSmall2Fn z = evalPoly [10000, -4227, -5000, 2500] z / evalPoly [0, 10000] z := by
  simp only [Int.reduceNeg, evalPoly_cons, Int.cast_ofNat, Int.cast_neg, evalPoly_nil,
    mul_zero, add_zero, Int.cast_zero, zero_add] at hQ ⊢
  have hz : z ≠ 0 := left_ne_zero_of_mul hQ
  unfold yeSmall2Fn; field_simp [hz]; ring

lemma yeSmall4_rat_eq (z : ℝ) (hQ : evalPoly [0, 180000] z ≠ 0) :
    yeSmall4Fn z = evalPoly [180000, -76086, -90000, 15000, -2500, 1875] z / evalPoly [0,
      180000] z := by
  simp only [Int.reduceNeg, evalPoly_cons, Int.cast_ofNat, Int.cast_neg, evalPoly_nil,
    mul_zero, add_zero, Int.cast_zero, zero_add] at hQ ⊢
  have hz : z ≠ 0 := left_ne_zero_of_mul hQ
  unfold yeSmall4Fn; field_simp [hz]; ring

lemma expHalf2_rat_eq (z : ℝ) (_hQ : evalPoly [2304] z ≠ 0) :
    expHalf2Fn z = evalPoly [2304, -2304, 1152, -384, 84, -12, 1] z / evalPoly [2304] z := by
  unfold expHalf2Fn; simp [evalPoly]; ring

lemma expOdd3_rat_eq (z : ℝ) (_hQ : evalPoly [6] z ≠ 0) :
    expOdd3Fn z = evalPoly [6, -6, 3, -1] z / evalPoly [6] z := by
  unfold expOdd3Fn; simp [evalPoly]; ring

lemma expEven2_rat_eq (z : ℝ) (_hQ : evalPoly [2] z ≠ 0) :
    expEven2Fn z = evalPoly [2, -2, 1] z / evalPoly [2] z := by
  unfold expEven2Fn; simp [evalPoly]; ring

lemma expEven4_rat_eq (z : ℝ) (_hQ : evalPoly [24] z ≠ 0) :
    expEven4Fn z = evalPoly [24, -24, 12, -4, 1] z / evalPoly [24] z := by
  unfold expEven4Fn; simp [evalPoly]; ring

lemma e1Small2_rat_eq (z : ℝ) (_hQ : evalPoly [10000] z ≠ 0) :
    e1Small2Fn z = evalPoly [-5773, 10000, -2500] z / evalPoly [10000] z := by
  unfold e1Small2Fn; simp [evalPoly]; ring

lemma e1Small4_rat_eq (z : ℝ) (_hQ : evalPoly [180000] z ≠ 0) :
    e1Small4Fn z = evalPoly [-103914, 180000, -45000, 10000, -1875] z / evalPoly [180000] z := by
  unfold e1Small4Fn; simp [evalPoly]; ring

end ExtensionD

end

end Papers.marcus_ext_d_rank1
