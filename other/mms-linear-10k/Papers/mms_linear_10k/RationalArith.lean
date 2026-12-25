module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "The Manickam-Miklos-Singhi Conjecture for All n >= 10k via Quartic SOS Moments,
Johnson Down-Up Contraction, and Three-Layer Abel Double-Counting",
Hexagon 2612.01626v1 (2026), https://hexagonmath.org/2612.01626v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/mms-linear-10k-lean/tree/b7d408f300801f907cf73f121be5cdf0a8010497
-/

public import Papers.mms_linear_10k.MomentEnvelopeAndEnergy
public import Papers.mms_linear_10k.AbelCounting

/-!
# Pure-Kernel Exact Rational Arithmetic and Certificate Checkers

Exact normalized rational arithmetic `Q`, soundness homomorphisms `Q.toReal`, and the
pure-kernel `decide` certificates for Regime A (`k ≥ 80`) and Regime B (`2 ≤ k ≤ 79`).
-/

namespace Papers.mms_linear_10k

@[expose] public section

open scoped BigOperators

namespace MMS10k


/-! ## Section 1: Pure-Kernel Exact Rational Arithmetic `Q` and `Q.toReal` Bridge -/

/-- Exact rational number represented as an integer numerator and positive natural denominator. -/
structure Q where
  /-- Numerator. -/
  num : Int
  /-- Denominator. -/
  den : Nat
  /-- Positivity of the denominator. -/
  den_pos : den > 0 := by decide
deriving Repr

/-- Reduce a rational number to lowest terms. -/
def Q.norm (q : Q) : Q :=
  let g := Int.gcd q.num q.den
  if hg : g > 0 then
    { num := q.num / (g : Int)
      den := q.den / g
      den_pos := by
        have h1 : g ∣ q.den := Nat.gcd_dvd_right q.num.natAbs q.den
        have h2 : q.den > 0 := q.den_pos
        exact Nat.div_pos (Nat.le_of_dvd h2 h1) hg }
  else q

/-- Construct and normalize a rational number. -/
def Q.mkNorm (num : Int) (den : Nat) (h : den > 0 := by decide) : Q :=
  Q.norm { num := num, den := den, den_pos := h }

/-- Exact rational addition. -/
def Q.add (a b : Q) : Q :=
  Q.norm { num := a.num * b.den + b.num * a.den
           den := a.den * b.den
           den_pos := Nat.mul_pos a.den_pos b.den_pos }

/-- Exact rational subtraction. -/
def Q.sub (a b : Q) : Q :=
  Q.norm { num := a.num * b.den - b.num * a.den
           den := a.den * b.den
           den_pos := Nat.mul_pos a.den_pos b.den_pos }

/-- Exact rational multiplication. -/
def Q.mul (a b : Q) : Q :=
  Q.norm { num := a.num * b.num
           den := a.den * b.den
           den_pos := Nat.mul_pos a.den_pos b.den_pos }

/-- Exact rational division by a positive rational. -/
def Q.divPos (a b : Q) (hb : b.num > 0) : Q :=
  Q.norm { num := a.num * (b.den : Int)
           den := a.den * b.num.toNat
           den_pos := by
             have h1 : b.num.toNat > 0 := by omega
             exact Nat.mul_pos a.den_pos h1 }

/-- Totalized rational division returning `0` when the divisor is non-positive. -/
def Q.divSafe (a b : Q) : Q :=
  if h : b.num > 0 then Q.divPos a b h else { num := 0, den := 1 }

/-- Boolean strict less-than test on `Q`. -/
def Q.lt (a b : Q) : Bool :=
  decide (a.num * (b.den : Int) < b.num * (a.den : Int))

/-- Boolean less-than-or-equal test on `Q`. -/
def Q.le (a b : Q) : Bool :=
  decide (a.num * (b.den : Int) ≤ b.num * (a.den : Int))

/-- Boolean equality test on `Q`. -/
def Q.eq (a b : Q) : Bool :=
  decide (a.num * (b.den : Int) == b.num * (a.den : Int))

/-- Maximum of two rationals. -/
def Q.max (a b : Q) : Q := if Q.le a b then b else a
/-- Minimum of two rationals. -/
def Q.min (a b : Q) : Q := if Q.le a b then a else b
/-- Square of a rational. -/
def Q.sq (a : Q) : Q := Q.mul a a
/-- Embed a natural number into `Q`. -/
def Q.ofNat (n : Nat) : Q := { num := (n : Int), den := 1 }

/-- Embedding `Q → ℝ`. -/
noncomputable def Q.toReal (q : Q) : ℝ := (q.num : ℝ) / (q.den : ℝ)

lemma Q.den_pos_real (q : Q) : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.den_pos

lemma Q.toReal_norm (q : Q) : (Q.norm q).toReal = q.toReal := by
  unfold Q.norm
  dsimp only
  split_ifs with hg
  · unfold Q.toReal
    dsimp only
    set g := Int.gcd q.num q.den
    have hdvd_n : (g : Int) ∣ q.num := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left q.num.natAbs q.den)
    have hdvd_d : g ∣ q.den := Nat.gcd_dvd_right q.num.natAbs q.den
    have hnum_eq : (q.num / (g : Int)) * (g : Int) = q.num := Int.ediv_mul_cancel hdvd_n
    have hden_eq : (q.den / g) * g = q.den := Nat.div_mul_cancel hdvd_d
    have hnumR : ((q.num / (g : Int) : Int) : ℝ) * (g : ℝ) = (q.num : ℝ) := by
      exact_mod_cast hnum_eq
    have hdenR : ((q.den / g : Nat) : ℝ) * (g : ℝ) = (q.den : ℝ) := by
      exact_mod_cast hden_eq
    have hg_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hg)
    have hqden_ne : (q.den : ℝ) ≠ 0 := ne_of_gt (Q.den_pos_real q)
    have hd_ne : ((q.den / g : Nat) : ℝ) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hdenR; exact hqden_ne hdenR.symm
    rw [div_eq_div_iff hd_ne hqden_ne]
    calc ((q.num / (g : Int) : Int) : ℝ) * (q.den : ℝ)
        = ((q.num / (g : Int) : Int) : ℝ) * (((q.den / g : Nat) : ℝ) * (g : ℝ)) := by rw [hdenR]
      _ = (((q.num / (g : Int) : Int) : ℝ) * (g : ℝ)) * ((q.den / g : Nat) : ℝ) := by ring
      _ = (q.num : ℝ) * ((q.den / g : Nat) : ℝ) := by rw [hnumR]
  · rfl

lemma Q.toReal_mkNorm (num : Int) (den : Nat) (h : den > 0) :
    (Q.mkNorm num den h).toReal = (num : ℝ) / (den : ℝ) := by
  unfold Q.mkNorm
  rw [Q.toReal_norm]
  rfl

lemma Q.toReal_ofNat (n : Nat) : (Q.ofNat n).toReal = (n : ℝ) := by
  unfold Q.ofNat Q.toReal; simp

lemma Q.toReal_add (a b : Q) : (Q.add a b).toReal = a.toReal + b.toReal := by
  unfold Q.add
  rw [Q.toReal_norm]
  unfold Q.toReal
  dsimp only
  have ha : (a.den : ℝ) ≠ 0 := ne_of_gt (Q.den_pos_real a)
  have hb : (b.den : ℝ) ≠ 0 := ne_of_gt (Q.den_pos_real b)
  push_cast
  field_simp [ha, hb]

lemma Q.toReal_sub (a b : Q) : (Q.sub a b).toReal = a.toReal - b.toReal := by
  unfold Q.sub
  rw [Q.toReal_norm]
  unfold Q.toReal
  dsimp only
  have ha : (a.den : ℝ) ≠ 0 := ne_of_gt (Q.den_pos_real a)
  have hb : (b.den : ℝ) ≠ 0 := ne_of_gt (Q.den_pos_real b)
  push_cast
  field_simp [ha, hb]

lemma Q.toReal_mul (a b : Q) : (Q.mul a b).toReal = a.toReal * b.toReal := by
  unfold Q.mul
  rw [Q.toReal_norm]
  unfold Q.toReal
  dsimp only
  have ha : (a.den : ℝ) ≠ 0 := ne_of_gt (Q.den_pos_real a)
  have hb : (b.den : ℝ) ≠ 0 := ne_of_gt (Q.den_pos_real b)
  push_cast
  field_simp [ha, hb]

lemma Q.toReal_sq (a : Q) : (Q.sq a).toReal = (a.toReal) ^ 2 := by
  unfold Q.sq; rw [Q.toReal_mul]; ring

lemma Q.toReal_divPos (a b : Q) (hb : b.num > 0) :
    (Q.divPos a b hb).toReal = a.toReal / b.toReal := by
  unfold Q.divPos
  rw [Q.toReal_norm]
  unfold Q.toReal
  dsimp only
  have ha : (a.den : ℝ) ≠ 0 := ne_of_gt (Q.den_pos_real a)
  have hbd : (b.den : ℝ) ≠ 0 := ne_of_gt (Q.den_pos_real b)
  have hbn : (b.num : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hb)
  have htoNat : ((b.num.toNat : Nat) : ℝ) = (b.num : ℝ) := by
    have : ((b.num.toNat : Nat) : Int) = b.num := Int.toNat_of_nonneg (le_of_lt hb)
    exact_mod_cast this
  push_cast
  rw [htoNat]
  field_simp [ha, hbd, hbn]

lemma Q.num_pos_of_toReal_pos {b : Q} (hb : 0 < b.toReal) : b.num > 0 := by
  unfold Q.toReal at hb
  have hbd : (0 : ℝ) < (b.den : ℝ) := Q.den_pos_real b
  have hbn : (0 : ℝ) < (b.num : ℝ) := (div_pos_iff_of_pos_right hbd).mp hb
  exact_mod_cast hbn

lemma Q.toReal_divSafe (a b : Q) (hb : 0 < b.toReal) :
    (Q.divSafe a b).toReal = a.toReal / b.toReal := by
  unfold Q.divSafe
  have hbn : b.num > 0 := Q.num_pos_of_toReal_pos hb
  simp only [hbn, ↓reduceDIte]
  exact Q.toReal_divPos a b hbn

lemma Q.toReal_lt_iff (a b : Q) : Q.lt a b = true ↔ a.toReal < b.toReal := by
  unfold Q.lt Q.toReal
  rw [decide_eq_true_iff, div_lt_div_iff₀ (Q.den_pos_real a) (Q.den_pos_real b)]
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

lemma Q.toReal_le_iff (a b : Q) : Q.le a b = true ↔ a.toReal ≤ b.toReal := by
  unfold Q.le Q.toReal
  rw [decide_eq_true_iff, div_le_div_iff₀ (Q.den_pos_real a) (Q.den_pos_real b)]
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

lemma Q.toReal_max (a b : Q) : (Q.max a b).toReal = Max.max a.toReal b.toReal := by
  unfold Q.max
  by_cases h : Q.le a b = true
  · simp only [h, ↓reduceIte]
    exact (max_eq_right ((Q.toReal_le_iff a b).mp h)).symm
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    have hgt : b.toReal < a.toReal := lt_of_not_ge (fun hle => h ((Q.toReal_le_iff a b).mpr hle))
    exact (max_eq_left (le_of_lt hgt)).symm

lemma Q.toReal_min (a b : Q) : (Q.min a b).toReal = Min.min a.toReal b.toReal := by
  unfold Q.min
  by_cases h : Q.le a b = true
  · simp only [h, ↓reduceIte]
    exact (min_eq_left ((Q.toReal_le_iff a b).mp h)).symm
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    have hgt : b.toReal < a.toReal := lt_of_not_ge (fun hle => h ((Q.toReal_le_iff a b).mpr hle))
    exact (min_eq_right (le_of_lt hgt)).symm

/-! ## Section 2: Pure-Kernel `decide` Rational Certificates -/

/-- Verify the quartic sum-of-squares certificate in exact rational arithmetic. -/
def checkSOS (a M b1 b0 A sh rem : Q) : Bool :=
  let c3_ok := Q.eq (Q.sub (Q.ofNat 2) a) (Q.mul (Q.ofNat 2) b1)
  let c2_ok := Q.eq (Q.sub (Q.ofNat 1) (Q.mul (Q.ofNat 2) a))
                    (Q.add (Q.add (Q.sq b1) (Q.mul (Q.ofNat 2) b0)) A)
  let c1_ok := Q.eq (Q.sub (Q.ofNat 0) a)
                    (Q.add (Q.mul (Q.mul (Q.ofNat 2) b1) b0) (Q.mul (Q.mul (Q.ofNat 2) A) sh))
  let c0_ok := Q.eq M (Q.add (Q.add (Q.sq b0) (Q.mul A (Q.sq sh))) rem)
  let pos_ok := Q.lt (Q.ofNat 0) a && Q.lt (Q.ofNat 0) A && Q.lt (Q.ofNat 0) rem
  c3_ok && c2_ok && c1_ok && c0_ok && pos_ok

theorem sos_P2_verified :
    checkSOS (Q.mkNorm 2 1) (Q.mkNorm 97 20)
             (Q.mkNorm 0 1) (Q.mkNorm (-93) 50)
             (Q.mkNorm 18 25) (Q.mkNorm (-25) 18) (Q.mkNorm 17 11250) = true := by
  decide

theorem sos_P173_verified :
    checkSOS (Q.mkNorm 173 100) (Q.mkNorm 1543 500)
             (Q.mkNorm 27 200) (Q.mkNorm (-38) 25)
             (Q.mkNorm 22471 40000) (Q.mkNorm (-26392) 22471) (Q.mkNorm 7533 11235500) = true := by
  decide

theorem sos_P85_verified :
    checkSOS (Q.mkNorm 8 5) (Q.mkNorm 2431 1000)
             (Q.mkNorm 1 5) (Q.mkNorm (-34) 25)
             (Q.mkNorm 12 25) (Q.mkNorm (-11) 10) (Q.mkNorm 3 5000) = true := by
  decide

/-- Single-layer uniform rational computation for Regime A (`k ≥ 80`). -/
def layerK80 (al et : Q) : Q × Q × Bool :=
  let E := Q.mkNorm 56 25
  let vMax := Q.mkNorm 5531 25000
  let rLo := Q.mkNorm 799 80
  let rHi := Q.mkNorm 11 1
  let kRatio := Q.mkNorm 80 79
  let invK := Q.mkNorm 1 80
  let inv2K := Q.mkNorm 1 160
  let muG := Q.mkNorm 1 9
  let one := Q.ofNat 1
  let oma := Q.sub one al
  let dMax := Q.divSafe vMax (Q.add vMax (Q.sq oma))
  let mLow := Q.sub (Q.mul (Q.ofNat 9) al) one
  let rhoLo := Q.sub et inv2K
  let rhoHi := Q.add et inv2K
  let fLo := Q.divSafe (Q.sub rLo one) (Q.sub rLo rhoLo)
  let fHi := Q.divSafe (Q.sub rHi one) (Q.sub rHi rhoHi)
  let gHi := Q.divSafe (Q.sub one rhoLo) (Q.sub rLo rhoLo)
  let muLow := Q.sub (Q.mul (Q.mul fLo rhoLo) mLow) gHi
  let b1 := Q.mul (Q.mul (Q.mul (Q.sq fHi) rhoHi) (Q.sub one rhoHi)) kRatio
  let b2 := Q.mul gHi (Q.divSafe (Q.sub rHi one) (Q.sub (Q.sub rHi rhoHi) invK))
  let vHi := Q.mul (Q.max b2 (Q.add b1 (Q.mul b2 (Q.sub one rhoLo)))) E
  let pLow := Q.divSafe (Q.sq muLow) (Q.add (Q.sq muLow) vHi)
  let lamHi := Q.mul rhoHi fHi
  let epsHi := Q.sq (Q.divSafe lamHi (Q.sub pLow muG))
  let ok := Q.lt (Q.ofNat 0) muLow && Q.lt muG pLow && Q.lt epsHi one
  (dMax, epsHi, ok)

/-- Check the 3-layer uniform certificate for Regime A (`k ≥ 80`). -/
def checkUniformK80 : Bool :=
  let c0Low := Q.mkNorm 571 1000
  let one := Q.ofNat 1
  let (d1, e1, ok1) := layerK80 (Q.mkNorm 2 5) (Q.mkNorm 19 50)
  let (d2, e2, ok2) := layerK80 (Q.mkNorm 11 20) (Q.mkNorm 1 4)
  let (d3, e3, ok3) := layerK80 (Q.mkNorm 7 10) (Q.mkNorm 9 50)
  let rhs := Q.add d1 (Q.add (Q.mul (Q.sub d2 d1) e1)
                       (Q.add (Q.mul (Q.sub d3 d2) e2)
                              (Q.mul (Q.sub one d3) e3)))
  ok1 && ok2 && ok3 && Q.le d1 d2 && Q.le d2 d3 && Q.le d3 one && Q.lt rhs c0Low

theorem uniform_step3_k_ge_80_verified : checkUniformK80 = true := by
  decide

/-- Per-`k` uniform rational Weak MMS lower bound `c0(10k - 1, k)` for `k ≥ 2`. -/
def c0LoQ (k : Nat) : Q :=
  let cStar := Q.mkNorm 45 97
  let mw := 10 * k - 1
  let c0N : Int := ((mw - k : Nat) : Int) * ((mw - 2 : Nat) : Int) * ((mw - 3 : Nat) : Int)
  let c0D : Nat := (mw - 1) * (3 * k * k + mw * mw + 3 - 3 * k * mw - 2 * mw)
  Q.mul cStar (Q.mkNorm c0N (if c0D > 0 then c0D else 1) (by split <;> omega))

/-- Per-`k` uniform rational variance upper bound `v_YU(10k, k)` for `k ≥ 2`. -/
def vHiYUQ (k : Nat) (hk : k ≥ 2) : Q :=
  let E := Q.mkNorm 56 25
  Q.mul (Q.mkNorm (((k - 1) * (8 * k) : Nat) : Int)
                  ((9 * k - 1) * (9 * k - 2))
                  (by have : 9 * k - 1 > 0 := by omega
                      have : 9 * k - 2 > 0 := by omega
                      exact Nat.mul_pos ‹_› ‹_›)) E

/-- Single-layer per-`k` uniform rational computation for Regime B (`2 ≤ k ≤ 79`). -/
def evalLayerK (k : Nat) (hk : k ≥ 2) (alNum alDen etNum etDen : Nat)
    (h1 : alDen > 0) (_h2 : etDen > 0) : Q × Q × Bool :=
  let E := Q.mkNorm 56 25
  let vHiYU := vHiYUQ k hk
  let muG := Q.mkNorm 1 9
  let one := Q.ofNat 1
  let al := Q.mkNorm (alNum : Int) alDen h1
  let oma := Q.sub one al
  let d := Q.divSafe vHiYU (Q.add vHiYU (Q.sq oma))
  let mLo := Q.sub (Q.mul al (Q.mkNorm ((9 * k - 1 : Nat) : Int) (k - 1) (by omega))) one
  if Q.lt (Q.mul (Q.ofNat k) E) (Q.sq mLo) then
    (d, Q.ofNat 0, Q.lt (Q.ofNat 0) mLo)
  else
    let sRaw := (2 * etNum * k + etDen) / (2 * etDen)
    let s := if sRaw < 1 then 1 else if sRaw ≥ k then k - 1 else sRaw
    let fLo := Q.mkNorm ((9 * k - 1 : Nat) : Int)
      (if 10 * k - 1 > s then 10 * k - 1 - s else 1) (by split <;> omega)
    let fHi := Q.mkNorm ((10 * k - 2 : Nat) : Int)
      (if 11 * k - 2 > s then 11 * k - 2 - s else 1) (by split <;> omega)
    let gHi := Q.mkNorm ((k - s : Nat) : Int)
      (if 10 * k - 1 > s then 10 * k - 1 - s else 1) (by split <;> omega)
    let sk := Q.mkNorm (s : Int) k (by omega)
    let muLo := Q.sub (Q.mul (Q.mul fLo sk) mLo) gHi
    let b1 := Q.mul (Q.sq fHi) (Q.mkNorm ((s * (k - s) : Nat) : Int) (k * (k - 1))
                               (by have : k > 0 := by omega
                                   have : k - 1 > 0 := by omega
                                   exact Nat.mul_pos ‹_› ‹_›))
    let b2 := Q.mul gHi (Q.mkNorm ((10 * k - 2 : Nat) : Int)
      (if 11 * k - 3 > s then 11 * k - 3 - s else 1) (by split <;> omega))
    let vUp := Q.mul (Q.max b2 (Q.add b1 (Q.mul b2 (Q.sub one sk)))) E
    let pLo := Q.divSafe (Q.sq muLo) (Q.add (Q.sq muLo) vUp)
    let lamHi := Q.mul sk fHi
    let eps := Q.min one (Q.sq (Q.divSafe lamHi (Q.sub pLo muG)))
    (d, eps, Q.lt (Q.ofNat 0) mLo && Q.lt (Q.ofNat 0) muLo && Q.lt muG pLo)

/-- Check the 3-layer uniform certificate for a specific `k` in Regime B. -/
def checkUniformForK (k : Nat) : Bool :=
  if hk : k ≥ 2 then
    let c0Lo := c0LoQ k
    let one := Q.ofNat 1
    let (d1, e1, ok1) := evalLayerK k hk 2 5 19 50 (by decide) (by decide)
    let (d2, e2, ok2) := evalLayerK k hk 11 20 1 4 (by decide) (by decide)
    let (d3, e3, ok3) := evalLayerK k hk 7 10 9 50 (by decide) (by decide)
    let rhs := Q.add d1 (Q.add (Q.mul (Q.sub d2 d1) e1)
                         (Q.add (Q.mul (Q.sub d3 d2) e2)
                                (Q.mul (Q.sub one d3) e3)))
    ok1 && ok2 && ok3 && Q.le d1 d2 && Q.le d2 d3 && Q.le d3 one && Q.lt rhs c0Lo
  else false

/-- Fail-closed fuel-safe range checker (`| _, 0 => false`). -/
def checkRangeLoop (kHi : Nat) : Nat → Nat → Bool
  | _, 0 => false
  | k, fuel' + 1 =>
      if k > kHi then true
      else if checkUniformForK k then checkRangeLoop kHi (k + 1) fuel'
      else false

/-- Check `checkUniformForK` across the integer range `[kLo, kHi]`. -/
def checkRangeUniformK (kLo kHi : Nat) : Bool :=
  checkRangeLoop kHi kLo (kHi - kLo + 2)

theorem step3_k_2_to_21_verified : checkRangeUniformK 2 21 = true := by decide
theorem step3_k_22_to_41_verified : checkRangeUniformK 22 41 = true := by decide
theorem step3_k_42_to_61_verified : checkRangeUniformK 42 61 = true := by decide
theorem step3_k_62_to_79_verified : checkRangeUniformK 62 79 = true := by decide

lemma checkRangeLoop_spec {kHi : Nat} :
    ∀ (fuel k : Nat), checkRangeLoop kHi k fuel = true →
      ∀ j, k ≤ j → j ≤ kHi → checkUniformForK j = true := by
  intro fuel
  induction fuel with
  | zero => intro k h; simp [checkRangeLoop] at h
  | succ fuel' ih =>
    intro k h j hkj hjkHi
    unfold checkRangeLoop at h
    split_ifs at h with hgt hchk
    · omega
    · by_cases heq : j = k
      · subst heq; exact hchk
      · exact ih (k + 1) h j (by omega) hjkHi

theorem step3_all_k_2_to_79 (k : Nat) (hk2 : 2 ≤ k) (hk79 : k ≤ 79) :
    checkUniformForK k = true := by
  by_cases h1 : k ≤ 21
  · exact checkRangeLoop_spec _ _ step3_k_2_to_21_verified k hk2 h1
  · by_cases h2 : k ≤ 41
    · exact checkRangeLoop_spec _ _ step3_k_22_to_41_verified k (by omega) h2
    · by_cases h3 : k ≤ 61
      · exact checkRangeLoop_spec _ _ step3_k_42_to_61_verified k (by omega) h3
      · exact checkRangeLoop_spec _ _ step3_k_62_to_79_verified k (by omega) hk79

/-! ## Section 3: Soundness of Regime A (`k ≥ 80`) and Regime B (`2 ≤ k ≤ 79`) -/

/-- Immediate escape when `μ(G_+) ≥ k / (n - k)`: then `|G_+| ≥ C(n - 1, k - 1) ≥ |B_-|`. -/
lemma bMinus_le_gPlus_of_large_muG {α : Type*}
    {n k : ℕ} (hk : 2 ≤ k) (hn : 10 * k ≤ n)
    {V : Finset α} (hVcard : V.card = n - 1) (x : α → ℝ)
    (hlarge : (k : ℝ) / ((n : ℝ) - k) ≤
      (((V.powersetCard k).filter (fun U => 0 ≤ ∑ i ∈ U, x i)).card : ℝ) /
        (Nat.choose (n - 1) k : ℝ)) :
    ((V.powersetCard (k - 1)).filter (fun T => 1 + ∑ i ∈ T, x i < 0)).card ≤
    ((V.powersetCard k).filter (fun U => 0 ≤ ∑ i ∈ U, x i)).card := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hnR : 10 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hCk_pos : (0 : ℝ) < (Nat.choose (n - 1) k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ n - 1)
  have hstep := choose_pred_mul_eq (n := n) (k := k) (by omega) (by omega)
  have hnk_pos : (0 : ℝ) < (n : ℝ) - k := by linarith
  have hch_eq : (Nat.choose (n - 1) (k - 1) : ℝ) =
      ((k : ℝ) / ((n : ℝ) - k)) * (Nat.choose (n - 1) k : ℝ) := by
    rw [div_mul_eq_mul_div, eq_div_iff (ne_of_gt hnk_pos)]; linarith
  have hG_ge : (Nat.choose (n - 1) (k - 1) : ℝ) ≤
      (((V.powersetCard k).filter (fun U => 0 ≤ ∑ i ∈ U, x i)).card : ℝ) := by
    rw [hch_eq]
    have hmul := mul_le_mul_of_nonneg_right hlarge (le_of_lt hCk_pos)
    rwa [div_mul_cancel₀ _ (ne_of_gt hCk_pos)] at hmul
  have hG_nat : Nat.choose (n - 1) (k - 1) ≤
      ((V.powersetCard k).filter (fun U => 0 ≤ ∑ i ∈ U, x i)).card := by exact_mod_cast hG_ge
  have hB_le : ((V.powersetCard (k - 1)).filter (fun T => 1 + ∑ i ∈ T, x i < 0)).card ≤
      Nat.choose (n - 1) (k - 1) := by
    calc _ ≤ (V.powersetCard (k - 1)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = Nat.choose (n - 1) (k - 1) := by rw [Finset.card_powersetCard, hVcard]
  exact le_trans hB_le hG_nat


end MMS10k

end

end Papers.mms_linear_10k
