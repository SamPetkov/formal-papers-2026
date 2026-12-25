module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Minimal Quadratic-Momentum Counterexamples to the Two-Dimensional Dixmier Conjecture, Four-Variable Jacobian Conjecture, and Poisson Conjecture with Full Lean 4 Kernel Verification",
Hexagon 2612.01605v1 (2026), https://hexagonmath.org/2612.01605v1, CC BY 4.0.
Adapted from https://github.com/SamPetkov/dc2-minimal-quadratic-lean/tree/229390567419b8235d1faf576741d85e2b8f08cc
-/

public import Papers.dc2_minimal_quadratic.KroneckerEngine

/-!
# Kronecker Constants, Projective `tauShiftBpoly`, and `MvQuadOp` Definition

Sections 1-2 and structure definition of Section 3 from `KroneckerBridge`.
-/

namespace Papers.dc2_minimal_quadratic

@[expose] public section

namespace DC2Minimal.PBW

/-! ### Section 1: Global Kronecker Constants & Structurally Recursive Powers -/

def natPowNat (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => a * natPowNat a n

lemma natPowNat_eq (a : ℕ) : ∀ n : ℕ, natPowNat a n = a ^ n
  | 0 => rfl
  | n + 1 => by simp only [natPowNat, natPowNat_eq a n, pow_succ']

def pow2_10 : ℕ := 1024
def pow2_100 : ℕ := natPowNat pow2_10 10
def KRON_M : ℕ := natPowNat pow2_100 10
def KRON_BQ : ℤ := 2 * (KRON_M : ℤ)
def KRON_DQ : ℕ := 46
def KRON_BX : ℤ := intPowNat KRON_BQ 47

def pow2_470 : ℕ := natPowNat pow2_100 4 * natPowNat pow2_10 7
def pow2_477 : ℕ := 128 * pow2_470
def pow2_480 : ℕ := 8 * pow2_477
def pow2_480_sq : ℕ := pow2_480 * pow2_480
def pow2_180 : ℕ := pow2_100 * natPowNat pow2_10 8

lemma pow2_10_eq : pow2_10 = 2 ^ 10 := by decide

lemma pow2_100_eq : pow2_100 = 2 ^ 100 := by
  unfold pow2_100; rw [natPowNat_eq, pow2_10_eq, ← pow_mul]

lemma KRON_M_eq : KRON_M = 2 ^ 1000 := by
  unfold KRON_M; rw [natPowNat_eq, pow2_100_eq, ← pow_mul]

lemma pow2_470_eq : pow2_470 = 2 ^ 470 := by
  unfold pow2_470; simp only [natPowNat_eq, pow2_100_eq, pow2_10_eq, ← pow_mul, ← pow_add]

lemma pow2_477_eq : pow2_477 = 2 ^ 477 := by
  unfold pow2_477; rw [pow2_470_eq, show (128 : ℕ) = 2 ^ 7 by decide, ← pow_add]

lemma pow2_480_eq : pow2_480 = 2 ^ 480 := by
  unfold pow2_480; rw [pow2_477_eq, show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add]

lemma pow2_480_sq_eq : pow2_480_sq = 2 ^ 960 := by
  unfold pow2_480_sq; rw [pow2_480_eq, ← pow_add]

lemma pow2_180_eq : pow2_180 = 2 ^ 180 := by
  unfold pow2_180; simp only [natPowNat_eq, pow2_100_eq, pow2_10_eq, ← pow_mul, ← pow_add]

lemma KRON_M_pos : 0 < KRON_M := by
  rw [KRON_M_eq]; positivity

lemma KRON_BX_eq : KRON_BX = (2 * (KRON_M : ℤ)) ^ (KRON_DQ + 1) := by
  unfold KRON_BX KRON_BQ KRON_DQ
  exact intPowNat_eq_pow (2 * (KRON_M : ℤ)) 47

lemma mvPoly2_eq_zero_of_kron (P : MvPolynomial (Fin 2) ℤ)
    (hdeg : ∀ m ∈ P.support, m 1 ≤ KRON_DQ)
    (hl1 : l1Norm P < KRON_M)
    (heval : MvPolynomial.eval ![KRON_BX, KRON_BQ] P = 0) : P = 0 := by
  apply mvPoly2_eq_zero_of_eval_eq_zero P KRON_DQ KRON_M KRON_M_pos hdeg
  · intro m
    exact lt_of_le_of_lt (abs_coeff_le_l1Norm P m) (by exact_mod_cast hl1)
  · rwa [← KRON_BX_eq]

lemma comm_slot_bound_lt_KRON_M {x t : ℕ} (hx : x ≤ 200 * pow2_480_sq) (ht : t < pow2_480_sq) :
    x + t < KRON_M := by
  have hM : KRON_M = 2 ^ 40 * pow2_480_sq := by
    rw [KRON_M_eq, pow2_480_sq_eq, ← pow_add]
  have hpos : 0 < pow2_480_sq := by rw [pow2_480_sq_eq]; positivity
  rw [hM]
  have h201 : 201 < 2 ^ 40 := by decide
  nlinarith

lemma pow2_180_mul_lt_KRON_M {k : ℕ} (hk : k < 2 ^ 10) : k * pow2_180 < KRON_M := by
  rw [pow2_180_eq, KRON_M_eq]
  have hsplit : (2 : ℕ) ^ 1000 = 2 ^ 820 * 2 ^ 180 := by rw [← pow_add]
  rw [hsplit]
  have hle : (2 : ℕ) ^ 10 ≤ 2 ^ 820 := pow_le_pow_right₀ (by decide) (by decide)
  have hlt : k < 2 ^ 820 := lt_of_lt_of_le hk hle
  exact Nat.mul_lt_mul_of_pos_right hlt (by positivity)

/-! ### Section 2: Extended `BPoly`, `mvDeriv`, `l1Norm`, `degQ`, and `tauShiftBpoly` Lemmas -/

lemma degQ_upolyToMv_le_sub_one : ∀ u : UPoly, ∀ m ∈ (upolyToMv u).support, m 1 ≤ u.length - 1
  | [] => by simp [upolyToMv]
  | [a] => by
      intro m hm
      simp only [upolyToMv, mul_zero, add_zero] at hm
      exact degQ_C_le a 0 m hm
  | a :: b :: bs => by
      intro m hm
      simp only [upolyToMv] at hm
      rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
      · exact degQ_C_le a _ m h1
      · have hmul := MvPolynomial.support_mul (MvPolynomial.X 1) (upolyToMv (b :: bs)) h2
        rcases Finset.mem_add.mp hmul with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
        have hm1 : m₁ = Finsupp.single 1 1 := by
          have : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℤ).support =
              {Finsupp.single 1 1} := by
            ext u; simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X, eq_comm]
          rw [this, Finset.mem_singleton] at hm₁; exact hm₁
        rw [hm1]
        have ih := degQ_upolyToMv_le_sub_one (b :: bs) m₂ hm₂
        simp only [Finsupp.add_apply, Finsupp.single_eq_same, List.length_cons] at ih ⊢
        omega

lemma degQ_bpolyToMv_le_sub_one : ∀ p : BPoly, ∀ m ∈ (bpolyToMv p).support, m 1 ≤ bpolyMaxQDeg p - 1
  | [] => by simp [bpolyToMv]
  | row :: rows => by
      intro m hm
      simp only [bpolyToMv] at hm
      simp only [bpolyMaxQDeg]
      rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
      · have := degQ_upolyToMv_le_sub_one row m h1; omega
      · have hmul := MvPolynomial.support_mul (MvPolynomial.X 0) (bpolyToMv rows) h2
        rcases Finset.mem_add.mp hmul with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
        have hm1 : m₁ = Finsupp.single 0 1 := by
          have : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ).support =
              {Finsupp.single 0 1} := by
            ext u; simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X, eq_comm]
          rw [this, Finset.mem_singleton] at hm₁; exact hm₁
        rw [hm1]
        have ih := degQ_bpolyToMv_le_sub_one rows m₂ hm₂
        simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte, zero_add]
        omega

lemma degQ_X0_pow_mul_le (k : ℕ) {P : MvPolynomial (Fin 2) ℤ} {D : ℕ}
    (hP : ∀ m ∈ P.support, m 1 ≤ D) :
    ∀ m ∈ (MvPolynomial.X 0 ^ k * P).support, m 1 ≤ D := by
  induction k with
  | zero => simpa using hP
  | succ k ih =>
      intro m hm
      rw [pow_succ', mul_assoc] at hm
      have hmul := MvPolynomial.support_mul (MvPolynomial.X 0) (MvPolynomial.X 0 ^ k * P) hm
      rcases Finset.mem_add.mp hmul with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
      have hm1 : m₁ = Finsupp.single 0 1 := by
        have : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ).support =
            {Finsupp.single 0 1} := by
          ext u; simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X, eq_comm]
        rw [this, Finset.mem_singleton] at hm₁; exact hm₁
      rw [hm1]
      simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte, zero_add]
      exact ih m₂ hm₂

lemma l1Norm_X0_pow_mul_le (k : ℕ) (P : MvPolynomial (Fin 2) ℤ) :
    l1Norm (MvPolynomial.X 0 ^ k * P) ≤ l1Norm P := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ', mul_assoc]
      calc l1Norm (MvPolynomial.X 0 * (MvPolynomial.X 0 ^ k * P))
          ≤ l1Norm (MvPolynomial.X 0) * l1Norm (MvPolynomial.X 0 ^ k * P) := l1Norm_mul_le _ _
        _ = l1Norm (MvPolynomial.X 0 ^ k * P) := by rw [l1Norm_X, one_mul]
        _ ≤ l1Norm P := ih

lemma degQ_mvDeriv_le (i : Fin 2) {P : MvPolynomial (Fin 2) ℤ} {D : ℕ}
    (hP : ∀ m ∈ P.support, m 1 ≤ D) :
    ∀ m ∈ (mvDeriv i P).support, m 1 ≤ D := by
  classical
  intro m hm
  unfold mvDeriv Finsupp.sum at hm
  have hex : ∃ u ∈ P.support, m ∈ (if u i = 0 then (0 : MvPolynomial (Fin 2) ℤ)
      else MvPolynomial.monomial (u - Finsupp.single i 1) ((u i : ℤ) * P.coeff u)).support := by
    by_contra hall
    push Not at hall
    have h0 : (∑ u ∈ P.support, if u i = 0 then (0 : MvPolynomial (Fin 2) ℤ)
        else MvPolynomial.monomial (u - Finsupp.single i 1) ((u i : ℤ) * P.coeff u)).coeff m = 0 := by
      rw [MvPolynomial.coeff_sum]
      exact Finset.sum_eq_zero fun u hu => MvPolynomial.notMem_support_iff.mp (hall u hu)
    exact MvPolynomial.mem_support_iff.mp hm h0
  rcases hex with ⟨u, hu, hmu⟩
  split_ifs at hmu with hui
  · simp at hmu
  · have hm_eq : m = u - Finsupp.single i 1 := by
      by_contra hne
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial, ite_eq_right (Ne.symm hne)] at hmu
      exact hmu rfl
    rw [hm_eq, Finsupp.tsub_apply]
    exact (Nat.sub_le _ _).trans (hP u hu)

lemma degQ_mono {P : MvPolynomial (Fin 2) ℤ} {D₁ D₂ : ℕ}
    (hP : ∀ m ∈ P.support, m 1 ≤ D₁) (hle : D₁ ≤ D₂) :
    ∀ m ∈ P.support, m 1 ≤ D₂ :=
  fun m hm => (hP m hm).trans hle

/-! #### Projective `tildeTau` Polynomial Shift `tauShiftBpoly` and Computable Evaluator `bpolyEvalT` -/

noncomputable def tauShiftUpoly : ℕ → UPoly → MvPolynomial (Fin 2) ℤ
  | _, [] => 0
  | 0, a :: _ => MvPolynomial.C a
  | n + 1, a :: as =>
      MvPolynomial.C a * MvPolynomial.X 0 ^ (n + 1) +
        (MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.C 2) * tauShiftUpoly n as

noncomputable def tauShiftBpoly (N : ℕ) : BPoly → MvPolynomial (Fin 2) ℤ
  | [] => 0
  | row :: rows => tauShiftUpoly N row + (-MvPolynomial.X 0) * tauShiftBpoly N rows

lemma degQ_tauShiftUpoly_le : ∀ (N : ℕ) (u : UPoly),
    ∀ m ∈ (tauShiftUpoly N u).support, m 1 ≤ N
  | _, [] => by simp [tauShiftUpoly]
  | 0, a :: _ => by
      intro m hm; simp only [tauShiftUpoly] at hm; exact degQ_C_le a 0 m hm
  | n + 1, a :: as => by
      intro m hm
      simp only [tauShiftUpoly] at hm
      rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
      · have h0 : ∀ u ∈ (MvPolynomial.C a : MvPolynomial (Fin 2) ℤ).support, u 1 ≤ n + 1 :=
          degQ_C_le a (n + 1)
        rw [mul_comm] at h1
        exact degQ_X0_pow_mul_le (n + 1) h0 m h1
      · have hlin : ∀ u ∈ ((MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.C (2 : ℤ) :
            MvPolynomial (Fin 2) ℤ)).support, u 1 ≤ 1 := by
          apply degQ_add_le
          · intro u hu
            have h1x : ∀ v ∈ (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℤ).support, v 1 ≤ 1 := by
              intro v hv
              have : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℤ).support =
                  {Finsupp.single 1 1} := by
                ext w; simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X, eq_comm]
              rw [this, Finset.mem_singleton] at hv; rw [hv]; simp
            exact degQ_X0_pow_mul_le 1 h1x u (by simpa using hu)
          · exact degQ_C_le 2 1
        have := degQ_mul_le hlin (degQ_tauShiftUpoly_le n as) m h2
        omega

lemma degQ_tauShiftBpoly_le (N : ℕ) : ∀ p : BPoly,
    ∀ m ∈ (tauShiftBpoly N p).support, m 1 ≤ N
  | [] => by simp [tauShiftBpoly]
  | row :: rows => by
      intro m hm
      simp only [tauShiftBpoly] at hm
      rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
      · exact degQ_tauShiftUpoly_le N row m h1
      · have hneg : (-MvPolynomial.X (0 : Fin 2)) * tauShiftBpoly N rows =
            -(MvPolynomial.X 0 ^ 1 * tauShiftBpoly N rows) := by simp
        rw [hneg] at h2
        exact degQ_neg_le (degQ_X0_pow_mul_le 1 (degQ_tauShiftBpoly_le N rows)) m h2

lemma l1Norm_tauShiftUpoly_le : ∀ (N : ℕ) (u : UPoly),
    l1Norm (tauShiftUpoly N u) ≤ 3 ^ N * upolyL1 u
  | _, [] => by simp [tauShiftUpoly, upolyL1, l1Norm_zero]
  | 0, a :: as => by
      simp only [tauShiftUpoly, pow_zero, one_mul, upolyL1, l1Norm_C]
      omega
  | n + 1, a :: as => by
      simp only [tauShiftUpoly, upolyL1]
      have hlin : l1Norm (MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.C (2 : ℤ)) ≤ 3 := by
        calc l1Norm (MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.C (2 : ℤ))
            ≤ l1Norm (MvPolynomial.X 0 * MvPolynomial.X 1) + l1Norm (MvPolynomial.C (2 : ℤ)) :=
              l1Norm_add_le _ _
          _ ≤ l1Norm (MvPolynomial.X 0) * l1Norm (MvPolynomial.X 1) + 2 := by
              rw [l1Norm_C]; exact Nat.add_le_add_right (l1Norm_mul_le _ _) 2
          _ = 3 := by rw [l1Norm_X, l1Norm_X]
      have h1 : l1Norm (MvPolynomial.C a * MvPolynomial.X 0 ^ (n + 1)) ≤ a.natAbs := by
        rw [mul_comm]
        exact (l1Norm_X0_pow_mul_le (n + 1) (MvPolynomial.C a)).trans (by rw [l1Norm_C])
      have h2 : l1Norm ((MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.C 2) *
          tauShiftUpoly n as) ≤ 3 * (3 ^ n * upolyL1 as) := by
        calc l1Norm ((MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.C 2) * tauShiftUpoly n as)
            ≤ l1Norm (MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.C 2) *
              l1Norm (tauShiftUpoly n as) := l1Norm_mul_le _ _
          _ ≤ 3 * (3 ^ n * upolyL1 as) := Nat.mul_le_mul hlin (l1Norm_tauShiftUpoly_le n as)
      have hpow : 3 ^ (n + 1) = 3 * 3 ^ n := pow_succ' 3 n
      have hge : 1 ≤ 3 ^ (n + 1) := Nat.one_le_pow _ _ (by decide)
      calc l1Norm (MvPolynomial.C a * MvPolynomial.X 0 ^ (n + 1) +
              (MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.C 2) * tauShiftUpoly n as)
          ≤ l1Norm (MvPolynomial.C a * MvPolynomial.X 0 ^ (n + 1)) +
            l1Norm ((MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.C 2) * tauShiftUpoly n as) :=
              l1Norm_add_le _ _
        _ ≤ a.natAbs + 3 * (3 ^ n * upolyL1 as) := Nat.add_le_add h1 h2
        _ ≤ 3 ^ (n + 1) * a.natAbs + 3 ^ (n + 1) * upolyL1 as := by
              have hpos : 0 < 3 ^ (n + 1) := Nat.lt_of_lt_of_le Nat.zero_lt_one hge
              have h1' : a.natAbs ≤ 3 ^ (n + 1) * a.natAbs := Nat.le_mul_of_pos_left _ hpos
              exact Nat.add_le_add h1' (by rw [hpow, Nat.mul_assoc])
        _ = 3 ^ (n + 1) * (a.natAbs + upolyL1 as) := (Nat.mul_add _ _ _).symm

lemma l1Norm_tauShiftBpoly_le (N : ℕ) : ∀ p : BPoly,
    l1Norm (tauShiftBpoly N p) ≤ 3 ^ N * bpolyL1 p
  | [] => by simp [tauShiftBpoly, bpolyL1, l1Norm_zero]
  | row :: rows => by
      simp only [tauShiftBpoly, bpolyL1]
      have h2 : l1Norm ((-MvPolynomial.X 0) * tauShiftBpoly N rows) ≤ l1Norm (tauShiftBpoly N rows) := by
        have : (-MvPolynomial.X (0 : Fin 2)) * tauShiftBpoly N rows =
            -(MvPolynomial.X 0 ^ 1 * tauShiftBpoly N rows) := by simp
        rw [this, l1Norm_neg]
        exact l1Norm_X0_pow_mul_le 1 _
      calc l1Norm (tauShiftUpoly N row + (-MvPolynomial.X 0) * tauShiftBpoly N rows)
          ≤ l1Norm (tauShiftUpoly N row) + l1Norm ((-MvPolynomial.X 0) * tauShiftBpoly N rows) :=
              l1Norm_add_le _ _
        _ ≤ 3 ^ N * upolyL1 row + 3 ^ N * bpolyL1 rows :=
              Nat.add_le_add (l1Norm_tauShiftUpoly_le N row) (h2.trans (l1Norm_tauShiftBpoly_le N rows))
        _ = 3 ^ N * (upolyL1 row + bpolyL1 rows) := (Nat.mul_add _ _ _).symm

/-- Linear-time projective Horner helper returning `(eval (tauShiftUpoly (len - 1) u), Bx ^ len)`. -/
def upolyEvalHomogAux (Bx v : ℤ) : UPoly → ℤ × ℤ
  | [] => (0, 1)
  | a :: as =>
      let p := upolyEvalHomogAux Bx v as
      (a * p.2 + v * p.1, Bx * p.2)

lemma upolyEvalHomogAux_snd (Bx v : ℤ) : ∀ u : UPoly, (upolyEvalHomogAux Bx v u).2 = Bx ^ u.length
  | [] => by simp [upolyEvalHomogAux]
  | _ :: as => by
      simp only [upolyEvalHomogAux, List.length_cons, pow_succ', upolyEvalHomogAux_snd Bx v as]

lemma tauShiftUpoly_add (k : ℕ) : ∀ (n : ℕ) (u : UPoly), u.length ≤ n + 1 →
    tauShiftUpoly (n + k) u = MvPolynomial.X 0 ^ k * tauShiftUpoly n u
  | _, [], _ => by simp [tauShiftUpoly]
  | 0, [a], _ => by
      cases k with
      | zero => simp [tauShiftUpoly]
      | succ k => simp [tauShiftUpoly]; ring
  | 0, _ :: _ :: _, hlen => by simp at hlen
  | n + 1, a :: as, hlen => by
      have hlen' : as.length ≤ n + 1 := by simp at hlen; omega
      have hstep : n + 1 + k = (n + k) + 1 := by omega
      rw [hstep]
      simp only [tauShiftUpoly]
      rw [tauShiftUpoly_add k n as hlen', pow_add]
      ring

lemma upolyEvalHomogAux_fst (Bx Bq : ℤ) : ∀ u : UPoly,
    (upolyEvalHomogAux Bx (Bx * Bq + 2) u).1 =
    MvPolynomial.eval ![Bx, Bq] (tauShiftUpoly (u.length - 1) u)
  | [] => by simp [upolyEvalHomogAux, tauShiftUpoly]
  | [a] => by simp [upolyEvalHomogAux, tauShiftUpoly]
  | a :: b :: bs => by
      have ih := upolyEvalHomogAux_fst Bx Bq (b :: bs)
      have hsnd := upolyEvalHomogAux_snd Bx (Bx * Bq + 2) (b :: bs)
      rw [upolyEvalHomogAux]
      dsimp only
      rw [ih, hsnd]
      simp only [List.length_cons, Nat.add_sub_cancel, tauShiftUpoly, map_add, map_mul, map_pow,
                 MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]

def upolyEvalT (N : ℕ) (Bx Bq : ℤ) (u : UPoly) : ℤ :=
  intPowNat Bx (N + 1 - u.length) * (upolyEvalHomogAux Bx (Bx * Bq + 2) u).1

def bpolyEvalT (N : ℕ) (Bx Bq : ℤ) : BPoly → ℤ
  | [] => 0
  | row :: rows => upolyEvalT N Bx Bq row + (-Bx) * bpolyEvalT N Bx Bq rows

lemma upolyEvalT_eq_eval (N : ℕ) (Bx Bq : ℤ) (u : UPoly) (hlen : u.length ≤ N + 1) :
    upolyEvalT N Bx Bq u = MvPolynomial.eval ![Bx, Bq] (tauShiftUpoly N u) := by
  cases u with
  | nil => simp [upolyEvalT, upolyEvalHomogAux, tauShiftUpoly]
  | cons a as =>
      unfold upolyEvalT
      rw [intPowNat_eq_pow, upolyEvalHomogAux_fst]
      have hN : N = ((a :: as).length - 1) + (N + 1 - (a :: as).length) := by
        simp only [List.length_cons] at hlen ⊢; omega
      conv_rhs => rw [hN]
      rw [tauShiftUpoly_add (N + 1 - (a :: as).length) ((a :: as).length - 1) (a :: as) (by simp)]
      simp only [map_mul, map_pow, MvPolynomial.eval_X, Matrix.cons_val_zero]

lemma bpolyEvalT_eq_eval (N : ℕ) (Bx Bq : ℤ) : ∀ p : BPoly, bpolyMaxQDeg p ≤ N + 1 →
    bpolyEvalT N Bx Bq p = MvPolynomial.eval ![Bx, Bq] (tauShiftBpoly N p)
  | [], _ => by simp [bpolyEvalT, tauShiftBpoly]
  | row :: rows, hdeg => by
      simp only [bpolyMaxQDeg, max_le_iff] at hdeg
      simp only [bpolyEvalT, tauShiftBpoly, map_add, map_mul, map_neg, MvPolynomial.eval_X,
                 Matrix.cons_val_zero]
      rw [upolyEvalT_eq_eval N Bx Bq row hdeg.1, bpolyEvalT_eq_eval N Bx Bq rows hdeg.2]

/-! ### Section 3: Quadratic-Momentum Operator Algebra & Commutator Normal Form -/

lemma P2_mul_mvToWeyl (ħ : ℤ) (f : MvPolynomial (Fin 2) ℤ) :
    ((WeylA2Param.P : WeylA2Param ℤ ħ) * WeylA2Param.P) * mvToWeyl ħ f =
    mvToWeyl ħ f * (WeylA2Param.P * WeylA2Param.P) +
      algebraMap ℤ (WeylA2Param ℤ ħ) (2 * ħ) * mvToWeyl ħ (mvDeriv 0 f) * WeylA2Param.P +
      algebraMap ℤ (WeylA2Param ℤ ħ) (ħ * ħ) * mvToWeyl ħ (mvDeriv 0 (mvDeriv 0 f)) := by
  have h1 := P_mul_mvToWeyl ħ f
  have h2 := P_mul_mvToWeyl ħ (mvDeriv 0 f)
  calc ((WeylA2Param.P : WeylA2Param ℤ ħ) * WeylA2Param.P) * mvToWeyl ħ f
      = WeylA2Param.P * (WeylA2Param.P * mvToWeyl ħ f) := mul_assoc _ _ _
    _ = WeylA2Param.P * (mvToWeyl ħ f * WeylA2Param.P +
          algebraMap ℤ (WeylA2Param ℤ ħ) ħ * mvToWeyl ħ (mvDeriv 0 f)) := by rw [h1]
    _ = (WeylA2Param.P * mvToWeyl ħ f) * WeylA2Param.P +
          algebraMap ℤ (WeylA2Param ℤ ħ) ħ * (WeylA2Param.P * mvToWeyl ħ (mvDeriv 0 f)) := by
          rw [mul_add, ← mul_assoc, ← mul_assoc, ← Algebra.commutes ħ WeylA2Param.P, mul_assoc, mul_assoc]
    _ = (mvToWeyl ħ f * WeylA2Param.P +
          algebraMap ℤ (WeylA2Param ℤ ħ) ħ * mvToWeyl ħ (mvDeriv 0 f)) * WeylA2Param.P +
        algebraMap ℤ (WeylA2Param ℤ ħ) ħ *
          (mvToWeyl ħ (mvDeriv 0 f) * WeylA2Param.P +
            algebraMap ℤ (WeylA2Param ℤ ħ) ħ * mvToWeyl ħ (mvDeriv 0 (mvDeriv 0 f))) := by
          rw [h1, h2]
    _ = mvToWeyl ħ f * (WeylA2Param.P * WeylA2Param.P) +
          (algebraMap ℤ (WeylA2Param ℤ ħ) ħ + algebraMap ℤ (WeylA2Param ℤ ħ) ħ) *
            mvToWeyl ħ (mvDeriv 0 f) * WeylA2Param.P +
          (algebraMap ℤ (WeylA2Param ℤ ħ) ħ * algebraMap ℤ (WeylA2Param ℤ ħ) ħ) *
            mvToWeyl ħ (mvDeriv 0 (mvDeriv 0 f)) := by
          simp only [add_mul, mul_add, mul_assoc]
          abel
    _ = _ := by
          rw [← map_add, ← two_mul, ← map_mul]

lemma PZ_mul_mvToWeyl (ħ : ℤ) (f : MvPolynomial (Fin 2) ℤ) :
    ((WeylA2Param.P : WeylA2Param ℤ ħ) * WeylA2Param.Z) * mvToWeyl ħ f =
    mvToWeyl ħ f * (WeylA2Param.P * WeylA2Param.Z) +
      algebraMap ℤ (WeylA2Param ℤ ħ) ħ * mvToWeyl ħ (mvDeriv 0 f) * WeylA2Param.Z +
      algebraMap ℤ (WeylA2Param ℤ ħ) ħ * mvToWeyl ħ (mvDeriv 1 f) * WeylA2Param.P +
      algebraMap ℤ (WeylA2Param ℤ ħ) (ħ * ħ) * mvToWeyl ħ (mvDeriv 0 (mvDeriv 1 f)) := by
  have hZ := Z_mul_mvToWeyl ħ f
  have hP := P_mul_mvToWeyl ħ f
  have hPq := P_mul_mvToWeyl ħ (mvDeriv 1 f)
  calc ((WeylA2Param.P : WeylA2Param ℤ ħ) * WeylA2Param.Z) * mvToWeyl ħ f
      = WeylA2Param.P * (WeylA2Param.Z * mvToWeyl ħ f) := mul_assoc _ _ _
    _ = WeylA2Param.P * (mvToWeyl ħ f * WeylA2Param.Z +
          algebraMap ℤ (WeylA2Param ℤ ħ) ħ * mvToWeyl ħ (mvDeriv 1 f)) := by rw [hZ]
    _ = (WeylA2Param.P * mvToWeyl ħ f) * WeylA2Param.Z +
          algebraMap ℤ (WeylA2Param ℤ ħ) ħ * (WeylA2Param.P * mvToWeyl ħ (mvDeriv 1 f)) := by
          rw [mul_add, ← mul_assoc, ← mul_assoc, ← Algebra.commutes ħ WeylA2Param.P, mul_assoc, mul_assoc]
    _ = (mvToWeyl ħ f * WeylA2Param.P +
          algebraMap ℤ (WeylA2Param ℤ ħ) ħ * mvToWeyl ħ (mvDeriv 0 f)) * WeylA2Param.Z +
        algebraMap ℤ (WeylA2Param ℤ ħ) ħ *
          (mvToWeyl ħ (mvDeriv 1 f) * WeylA2Param.P +
            algebraMap ℤ (WeylA2Param ℤ ħ) ħ * mvToWeyl ħ (mvDeriv 0 (mvDeriv 1 f))) := by
          rw [hP, hPq]
    _ = _ := by
          rw [map_mul]
          simp only [add_mul, mul_add, mul_assoc]
          abel

lemma Z2_mul_mvToWeyl (ħ : ℤ) (f : MvPolynomial (Fin 2) ℤ) :
    ((WeylA2Param.Z : WeylA2Param ℤ ħ) * WeylA2Param.Z) * mvToWeyl ħ f =
    mvToWeyl ħ f * (WeylA2Param.Z * WeylA2Param.Z) +
      algebraMap ℤ (WeylA2Param ℤ ħ) (2 * ħ) * mvToWeyl ħ (mvDeriv 1 f) * WeylA2Param.Z +
      algebraMap ℤ (WeylA2Param ℤ ħ) (ħ * ħ) * mvToWeyl ħ (mvDeriv 1 (mvDeriv 1 f)) := by
  have h1 := Z_mul_mvToWeyl ħ f
  have h2 := Z_mul_mvToWeyl ħ (mvDeriv 1 f)
  calc ((WeylA2Param.Z : WeylA2Param ℤ ħ) * WeylA2Param.Z) * mvToWeyl ħ f
      = WeylA2Param.Z * (WeylA2Param.Z * mvToWeyl ħ f) := mul_assoc _ _ _
    _ = WeylA2Param.Z * (mvToWeyl ħ f * WeylA2Param.Z +
          algebraMap ℤ (WeylA2Param ℤ ħ) ħ * mvToWeyl ħ (mvDeriv 1 f)) := by rw [h1]
    _ = (WeylA2Param.Z * mvToWeyl ħ f) * WeylA2Param.Z +
          algebraMap ℤ (WeylA2Param ℤ ħ) ħ * (WeylA2Param.Z * mvToWeyl ħ (mvDeriv 1 f)) := by
          rw [mul_add, ← mul_assoc, ← mul_assoc, ← Algebra.commutes ħ WeylA2Param.Z, mul_assoc, mul_assoc]
    _ = (mvToWeyl ħ f * WeylA2Param.Z +
          algebraMap ℤ (WeylA2Param ℤ ħ) ħ * mvToWeyl ħ (mvDeriv 1 f)) * WeylA2Param.Z +
        algebraMap ℤ (WeylA2Param ℤ ħ) ħ *
          (mvToWeyl ħ (mvDeriv 1 f) * WeylA2Param.Z +
            algebraMap ℤ (WeylA2Param ℤ ħ) ħ * mvToWeyl ħ (mvDeriv 1 (mvDeriv 1 f))) := by
          rw [h1, h2]
    _ = mvToWeyl ħ f * (WeylA2Param.Z * WeylA2Param.Z) +
          (algebraMap ℤ (WeylA2Param ℤ ħ) ħ + algebraMap ℤ (WeylA2Param ℤ ħ) ħ) *
            mvToWeyl ħ (mvDeriv 1 f) * WeylA2Param.Z +
          (algebraMap ℤ (WeylA2Param ℤ ħ) ħ * algebraMap ℤ (WeylA2Param ℤ ħ) ħ) *
            mvToWeyl ħ (mvDeriv 1 (mvDeriv 1 f)) := by
          simp only [add_mul, mul_add, mul_assoc]
          abel
    _ = _ := by
          rw [← map_add, ← two_mul, ← map_mul]

/-- Symbolic quadratic-momentum differential operator over `ℤ[x, q]`. -/
structure MvQuadOp where
  a20 : MvPolynomial (Fin 2) ℤ
  a11 : MvPolynomial (Fin 2) ℤ
  a02 : MvPolynomial (Fin 2) ℤ
  a10 : MvPolynomial (Fin 2) ℤ
  a01 : MvPolynomial (Fin 2) ℤ
  a00 : MvPolynomial (Fin 2) ℤ

end DC2Minimal.PBW

end Papers.dc2_minimal_quadratic
