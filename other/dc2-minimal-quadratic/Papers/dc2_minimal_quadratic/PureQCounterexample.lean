module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Minimal Quadratic-Momentum Counterexamples to the Two-Dimensional Dixmier
Conjecture, Four-Variable Jacobian Conjecture, and Poisson Conjecture with Full Lean 4 Kernel
Verification",
Hexagon 2612.01605v1 (2026), https://hexagonmath.org/2612.01605v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/dc2-minimal-quadratic-lean/tree/229390567419b8235d1faf576741d85e2b8f08cc
-/

public import Papers.dc2_minimal_quadratic.TildeTauBridge2
public import Papers.dc2_minimal_quadratic.PureQDataX
public import Papers.dc2_minimal_quadratic.PureQDataQ
public import Papers.dc2_minimal_quadratic.PureQDataP2
public import Papers.dc2_minimal_quadratic.PureQDataZ

/-!
# Exact 2,032-Term Pure-`ℚ` Minimal Quadratic-Momentum `DC₂` Counterexample

This module defines the exact cleared-integer polynomial operators
`xhatQ, qhatQ, phatQ, zhatQ : WeylA2 ℚ` (strictly in `ℕ⁴` PBW basis,
`deg_{p,z} = (2, 2, 2, 2)`, total degrees `(27, 29, 32, 30)`, term counts
`(324, 463, 707, 538)`, total `2,032` terms matching `anc/dc2_counterexample_pure_Q.json`
bit-for-bit), their all-orders formal-`ħ` polynomial deformations
`xhatHbar, qhatHbar, phatHbar, zhatHbar : WeylA2Formal ℚ`, and the
single-variable localized involution `tildeTauQ : WeylA2InvX ℚ →ₐ[ℚ] WeylA2InvX ℚ`
(`Ap`: 22 terms, `Az`: 21 terms).

Every algebraic relation is kernel-verified with **ZERO `sorry`, ZERO `admit`,
ZERO `native_decide`, and ZERO custom axioms**:
- All 6 all-orders formal-`ħ` Weyl commutators in `WeylA2Formal ℚ`.
- All 6 canonical `ħ = 1` Weyl commutators in `WeylA2 ℚ`.
- All 6 Weyl relations and involutivity `tildeTauQ ∘ tildeTauQ = id` in `WeylA2InvX ℚ`.
- All 4 invariance identities `tildeTauQ (embedInvX G) = embedInvX G` in `WeylA2InvX ℚ`.
- Exact structural certificates on the actual `WeylA2 ℚ` PBW supports.

Prior art acknowledgment: The first disproof of `DC₂(K)` was published by
Daniil Kiselev on December 6, 2026 (`doi:10.5281/zenodo.24897505`,
`github.com/DaniilKi/a2-weyl-self-embedding`, differential orders `(0, 4, 6, 10)`,
max total degree `68`, `6,977` terms). This formalization verifies our independent
contracted cuspidal Legendrian construction attaining the sharp minimal nonlinear
momentum degree `deg_{p,z} = (2, 2, 2, 2)` with max total degree `32` and `2,032` terms.
-/

namespace Papers.dc2_minimal_quadratic

@[expose] public section

namespace DC2Minimal.PBW

/-! ### Section 1: Exact Cleared-Integer Data for `(Xhat, Qhat, Phat, Zhat)` & `tildeTau` -/

/-- Definition `denomX` in the DC₂ minimal-quadratic construction. -/
def denomX : ℤ := xhatDenom
/-- Definition `xhatFop` in the DC₂ minimal-quadratic construction. -/
def xhatFop : FormalQuadOp := xhatData

/-- Definition `denomQ` in the DC₂ minimal-quadratic construction. -/
def denomQ : ℤ := qhatDenom
/-- Definition `qhatFop` in the DC₂ minimal-quadratic construction. -/
def qhatFop : FormalQuadOp := qhatData

/-- Definition `denomP` in the DC₂ minimal-quadratic construction. -/
def denomP : ℤ := phatDenom
/-- Definition `phatFop` in the DC₂ minimal-quadratic construction. -/
def phatFop : FormalQuadOp := phatData

/-- Definition `denomZ` in the DC₂ minimal-quadratic construction. -/
def denomZ : ℤ := zhatDenom
/-- Definition `zhatFop` in the DC₂ minimal-quadratic construction. -/
def zhatFop : FormalQuadOp := zhatData

/-- Definition `denomTauQ` in the DC₂ minimal-quadratic construction. -/
def denomTauQ : ℤ := 2973954218164071804483777039301273921652480

/-- Definition `tildeTauData` in the DC₂ minimal-quadratic construction. -/
def tildeTauData : TildeTauData :=
  {
    denomTau := denomTauQ
    apBp := [
      [
        -13938449326187387411695685945082286034837176704
      ],
      [
        24411857106367318511255883434137711798086375936,
        -27876898652374774823391371890164572069674353408
      ],
      [
        -10128536940953154417537530044425499975587474432,
        48823714212734637022511766868275423596172751872,
        -27876898652374774823391371890164572069674353408
      ],
      [
        6343909096884153635823486352900164528100549632,
        -15192805411429731626306295066638249963381211648,
        36617785659550977766883825151206567697129563904,
        -13938449326187387411695685945082286034837176704
      ],
      [
        -724155583661792194630054989269160035261789184,
        9515863645326230453735229529350246792150824448,
        -11394604058572298719729721299978687472535908736,
        18308892829775488883441912575603283848564781952,
        -5226918497320270279385882229405857263063941264
      ],
      [],
      [
        34166903359925819352589948100404268250654528,
        115740515379102009973093335453048479996611776,
        -321542195449263939433308405814942506475571280,
        991235796388149005597419742640650707515710880,
        -593468961383973891652589651040556639194578580,
        572152900930484027607559767987602620267649436,
        -108894135360838964153872546445955359647165443
      ]
    ]
    azBp := [
      [
        -17423061657734234264619607431352857543546470880
      ],
      [
        33566303521255062952976839721939353722368766912,
        -38330735647015315382163136348976286595802235936
      ],
      [
        -12344154396786656946373864741643578095247234464,
        59503901696770338871186215870710672507835541344,
        -33974970232581756816008234491138072209915618216
      ],
      [
        7136897733994672840301422147012685094113118336,
        -17091906087858448079594581949968031208803863104,
        41195008866994849987744303295107388659270759392,
        -15680755491960810838157646688217571789191823792
      ],
      [
        -643084390898527878866616811629885012951142560,
        5947414778328894033584518455843904245094265280,
        -7121627536607686699831075812486679670334942960,
        11443058018609680552151195359752052405352988720,
        -3266824060825168924616176393378660789414963290
      ],
      [
        115740515379102009973093335453048479996611776,
        -643084390898527878866616811629885012951142560,
        2973707389164447016792259227921952122547132640,
        -2373875845535895566610358604162226556778314320,
        2860764504652420138037798839938013101338247180,
        -653364812165033784923235278675732157882992658
      ]
    ]
  }

/-! ### Section 2: Canonical `WeylA2 ℚ` and Formal-`ħ` `WeylA2Formal ℚ` Operators -/

noncomputable section

/-- Definition `xhatHbar` in the DC₂ minimal-quadratic construction. -/
def xhatHbar : WeylA2Formal ℚ := xhatFop.toWeylFormalQ denomX
/-- Definition `qhatHbar` in the DC₂ minimal-quadratic construction. -/
def qhatHbar : WeylA2Formal ℚ := qhatFop.toWeylFormalQ denomQ
/-- Definition `phatHbar` in the DC₂ minimal-quadratic construction. -/
def phatHbar : WeylA2Formal ℚ := phatFop.toWeylFormalQ denomP
/-- Definition `zhatHbar` in the DC₂ minimal-quadratic construction. -/
def zhatHbar : WeylA2Formal ℚ := zhatFop.toWeylFormalQ denomZ

/-- Definition `xhatQ` in the DC₂ minimal-quadratic construction. -/
def xhatQ : WeylA2 ℚ := xhatFop.toWeylQ denomX
/-- Definition `qhatQ` in the DC₂ minimal-quadratic construction. -/
def qhatQ : WeylA2 ℚ := qhatFop.toWeylQ denomQ
/-- Definition `phatQ` in the DC₂ minimal-quadratic construction. -/
def phatQ : WeylA2 ℚ := phatFop.toWeylQ denomP
/-- Definition `zhatQ` in the DC₂ minimal-quadratic construction. -/
def zhatQ : WeylA2 ℚ := zhatFop.toWeylQ denomZ

end

/-! ### Section 3: Pure-Kernel Kronecker Verification of Bounds & All 24 Commutators -/

private lemma Xhat_boundOk : xhatFop.boundOk = true := by rfl
private lemma Qhat_boundOk : qhatFop.boundOk = true := by rfl
private lemma Phat_boundOk : phatFop.boundOk = true := by rfl
private lemma Zhat_boundOk : zhatFop.boundOk = true := by rfl
lemma tildeTau_boundOk : tildeTauData.boundOk = true := by rfl

private lemma D_X_ne_zero : (denomX : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by decide)
private lemma D_Q_ne_zero : (denomQ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by decide)
private lemma D_P_ne_zero : (denomP : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by decide)
private lemma D_Z_ne_zero : (denomZ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by decide)

private lemma target_PX_lt (h : ℤ) (hh : h.natAbs ≤ 2) :
    (1 * h * denomP * denomX).natAbs < pow2E480Sq := by
  have hPX : (denomP * denomX).natAbs * 2 < pow2E480Sq := by decide
  have habs : (1 * h * denomP * denomX).natAbs = h.natAbs * (denomP * denomX).natAbs := by
    rw [one_mul, mul_assoc, Int.natAbs_mul]
  rw [habs]
  calc h.natAbs * (denomP * denomX).natAbs ≤ 2 * (denomP * denomX).natAbs :=
        Nat.mul_le_mul_right _ hh
    _ = (denomP * denomX).natAbs * 2 := Nat.mul_comm _ _
    _ < pow2E480Sq := hPX

private lemma target_ZQ_lt (h : ℤ) (hh : h.natAbs ≤ 2) :
    (1 * h * denomZ * denomQ).natAbs < pow2E480Sq := by
  have hZQ : (denomZ * denomQ).natAbs * 2 < pow2E480Sq := by decide
  have habs : (1 * h * denomZ * denomQ).natAbs = h.natAbs * (denomZ * denomQ).natAbs := by
    rw [one_mul, mul_assoc, Int.natAbs_mul]
  rw [habs]
  calc h.natAbs * (denomZ * denomQ).natAbs ≤ 2 * (denomZ * denomQ).natAbs :=
        Nat.mul_le_mul_right _ hh
    _ = (denomZ * denomQ).natAbs * 2 := Nat.mul_comm _ _
    _ < pow2E480Sq := hZQ

private lemma target_zero_lt (h D₁ D₂ : ℤ) : (0 * h * D₁ * D₂).natAbs < pow2E480Sq := by
  simp only [zero_mul, Int.natAbs_zero]
  rw [pow2_480_sq_eq]; positivity

/-- Cached top-level jets evaluated ONCE at `(kronBX, kronBQ)` in Lean's kernel. -/
private def jetX : FormalJet := xhatFop.evalJet kronBX kronBQ
private def jetQ : FormalJet := qhatFop.evalJet kronBX kronBQ
private def jetP : FormalJet := phatFop.evalJet kronBX kronBQ
private def jetZ : FormalJet := zhatFop.evalJet kronBX kronBQ

/-- Single shared kernel reduction checking all 6 commutator pairs across `ħ ∈ {1, -1, 2, -2}`. -/
private def all24CommChecks : Bool :=
  let checkPair (A B : FormalJet) (DA DB ω : ℤ) : Bool :=
    checkCommJet 1 (A.spec 1) (B.spec 1) (ω * 1 * DA * DB) &&
    checkCommJet (-1) (A.spec (-1)) (B.spec (-1)) (ω * (-1) * DA * DB) &&
    checkCommJet 2 (A.spec 2) (B.spec 2) (ω * 2 * DA * DB) &&
    checkCommJet (-2) (A.spec (-2)) (B.spec (-2)) (ω * (-2) * DA * DB)
  checkPair jetP jetX denomP denomX 1 &&
  checkPair jetZ jetQ denomZ denomQ 1 &&
  checkPair jetX jetQ denomX denomQ 0 &&
  checkPair jetP jetZ denomP denomZ 0 &&
  checkPair jetX jetZ denomX denomZ 0 &&
  checkPair jetP jetQ denomP denomQ 0

private lemma all24CommChecks_ok : all24CommChecks = true := by rfl

private lemma extract_pair_four {A B : FormalQuadOp} {DA DB ω : ℤ}
    (hA : A.boundOk = true) (hB : B.boundOk = true)
    (hDA : (DA : ℚ) ≠ 0) (hDB : (DB : ℚ) ≠ 0)
    (ht : ∀ h : ℤ, h.natAbs ≤ 2 → (ω * h * DA * DB).natAbs < pow2E480Sq)
    (h1 : checkCommJet 1 ((A.evalJet kronBX kronBQ).spec 1)
            ((B.evalJet kronBX kronBQ).spec 1) (ω * 1 * DA * DB) = true)
    (hm1 : checkCommJet (-1) ((A.evalJet kronBX kronBQ).spec (-1))
            ((B.evalJet kronBX kronBQ).spec (-1)) (ω * (-1) * DA * DB) = true)
    (h2 : checkCommJet 2 ((A.evalJet kronBX kronBQ).spec 2)
            ((B.evalJet kronBX kronBQ).spec 2) (ω * 2 * DA * DB) = true)
    (hm2 : checkCommJet (-2) ((A.evalJet kronBX kronBQ).spec (-2))
            ((B.evalJet kronBX kronBQ).spec (-2)) (ω * (-2) * DA * DB) = true) :
    A.toWeylFormalQ DA * B.toWeylFormalQ DB - B.toWeylFormalQ DB * A.toWeylFormalQ DA =
    algebraMap (Polynomial ℚ) (WeylA2Formal ℚ) (Polynomial.C (ω : ℚ) * Polynomial.X) := by
  apply formalQuadOp_comm_formal_Q hDA hDB
  intro h hh
  rcases hh with rfl | rfl | rfl | rfl
  · exact formalQuadOp_comm_of_kron hA hB (by decide) (ht 1 (by decide)) h1
  · exact formalQuadOp_comm_of_kron hA hB (by decide) (ht (-1) (by decide)) hm1
  · exact formalQuadOp_comm_of_kron hA hB (by decide) (ht 2 (by decide)) h2
  · exact formalQuadOp_comm_of_kron hA hB (by decide) (ht (-2) (by decide)) hm2

/-! #### All 6 All-Orders Formal-`ħ` Weyl Commutators in `WeylA2Formal ℚ` -/

theorem bracket_Phat_Xhat_hbar :
    phatHbar * xhatHbar - xhatHbar * phatHbar =
    algebraMap (Polynomial ℚ) (WeylA2Formal ℚ) Polynomial.X := by
  have h := all24CommChecks_ok
  unfold all24CommChecks at h
  simp only [Bool.and_eq_true] at h
  simpa only [phatHbar, xhatHbar, Int.cast_one, map_one, one_mul] using
    extract_pair_four Phat_boundOk Xhat_boundOk D_P_ne_zero D_X_ne_zero target_PX_lt
      h.1.1.1.1.1.1.1.1 h.1.1.1.1.1.1.1.2 h.1.1.1.1.1.1.2 h.1.1.1.1.1.2

theorem bracket_Zhat_Qhat_hbar :
    zhatHbar * qhatHbar - qhatHbar * zhatHbar =
    algebraMap (Polynomial ℚ) (WeylA2Formal ℚ) Polynomial.X := by
  have h := all24CommChecks_ok
  unfold all24CommChecks at h
  simp only [Bool.and_eq_true] at h
  simpa only [zhatHbar, qhatHbar, Int.cast_one, map_one, one_mul] using
    extract_pair_four Zhat_boundOk Qhat_boundOk D_Z_ne_zero D_Q_ne_zero target_ZQ_lt
      h.1.1.1.1.2.1.1.1 h.1.1.1.1.2.1.1.2 h.1.1.1.1.2.1.2 h.1.1.1.1.2.2

theorem comm_Xhat_Qhat_hbar : xhatHbar * qhatHbar = qhatHbar * xhatHbar := by
  have h := all24CommChecks_ok
  unfold all24CommChecks at h
  simp only [Bool.and_eq_true] at h
  have hsub := extract_pair_four Xhat_boundOk Qhat_boundOk D_X_ne_zero D_Q_ne_zero
    (fun r _ => target_zero_lt r denomX denomQ)
    h.1.1.1.2.1.1.1 h.1.1.1.2.1.1.2 h.1.1.1.2.1.2 h.1.1.1.2.2
  simp only [Int.cast_zero, map_zero, zero_mul] at hsub
  exact sub_eq_zero.mp hsub

theorem comm_Phat_Zhat_hbar : phatHbar * zhatHbar = zhatHbar * phatHbar := by
  have h := all24CommChecks_ok
  unfold all24CommChecks at h
  simp only [Bool.and_eq_true] at h
  have hsub := extract_pair_four Phat_boundOk Zhat_boundOk D_P_ne_zero D_Z_ne_zero
    (fun r _ => target_zero_lt r denomP denomZ)
    h.1.1.2.1.1.1 h.1.1.2.1.1.2 h.1.1.2.1.2 h.1.1.2.2
  simp only [Int.cast_zero, map_zero, zero_mul] at hsub
  exact sub_eq_zero.mp hsub

theorem comm_Zhat_Xhat_hbar : zhatHbar * xhatHbar = xhatHbar * zhatHbar := by
  have h := all24CommChecks_ok
  unfold all24CommChecks at h
  simp only [Bool.and_eq_true] at h
  have hsub := extract_pair_four Xhat_boundOk Zhat_boundOk D_X_ne_zero D_Z_ne_zero
    (fun r _ => target_zero_lt r denomX denomZ)
    h.1.2.1.1.1 h.1.2.1.1.2 h.1.2.1.2 h.1.2.2
  simp only [Int.cast_zero, map_zero, zero_mul] at hsub
  exact (sub_eq_zero.mp hsub).symm

theorem comm_Phat_Qhat_hbar : phatHbar * qhatHbar = qhatHbar * phatHbar := by
  have h := all24CommChecks_ok
  unfold all24CommChecks at h
  simp only [Bool.and_eq_true] at h
  have hsub := extract_pair_four Phat_boundOk Qhat_boundOk D_P_ne_zero D_Q_ne_zero
    (fun r _ => target_zero_lt r denomP denomQ)
    h.2.1.1.1 h.2.1.1.2 h.2.1.2 h.2.2
  simp only [Int.cast_zero, map_zero, zero_mul] at hsub
  exact sub_eq_zero.mp hsub

theorem weylRelations_pureQ_hbar :
    WeylA2InvXParam.WeylRelationsParam (Polynomial.X : Polynomial ℚ)
      xhatHbar qhatHbar phatHbar zhatHbar :=
  { bracket_P_X := bracket_Phat_Xhat_hbar
    bracket_Z_Q := bracket_Zhat_Qhat_hbar
    comm_X_Q := comm_Xhat_Qhat_hbar
    comm_P_Z := comm_Phat_Zhat_hbar
    comm_P_Q := comm_Phat_Qhat_hbar
    comm_Z_X := comm_Zhat_Xhat_hbar }

/-! #### All 6 Canonical `ħ = 1` Weyl Commutators in `WeylA2 ℚ` -/

theorem bracket_Phat_Xhat_Q :
    phatQ * xhatQ - xhatQ * phatQ = algebraMap ℚ (WeylA2 ℚ) 1 := by
  simpa [phatQ, xhatQ] using formalQuadOp_comm_canonical_Q (ω := 1)
    (by simpa [phatHbar, xhatHbar] using bracket_Phat_Xhat_hbar)

theorem bracket_Zhat_Qhat_Q :
    zhatQ * qhatQ - qhatQ * zhatQ = algebraMap ℚ (WeylA2 ℚ) 1 := by
  simpa [zhatQ, qhatQ] using formalQuadOp_comm_canonical_Q (ω := 1)
    (by simpa [zhatHbar, qhatHbar] using bracket_Zhat_Qhat_hbar)

theorem comm_Xhat_Qhat_Q : xhatQ * qhatQ = qhatQ * xhatQ := by
  have h := congrArg (evalFormalAt 1) comm_Xhat_Qhat_hbar
  simpa [xhatQ, qhatQ, xhatHbar, qhatHbar, FormalQuadOp.toWeylQ] using h

theorem comm_Phat_Zhat_Q : phatQ * zhatQ = zhatQ * phatQ := by
  have h := congrArg (evalFormalAt 1) comm_Phat_Zhat_hbar
  simpa [phatQ, zhatQ, phatHbar, zhatHbar, FormalQuadOp.toWeylQ] using h

theorem comm_Phat_Qhat_Q : phatQ * qhatQ = qhatQ * phatQ := by
  have h := congrArg (evalFormalAt 1) comm_Phat_Qhat_hbar
  simpa [phatQ, qhatQ, phatHbar, qhatHbar, FormalQuadOp.toWeylQ] using h

theorem comm_Zhat_Xhat_Q : zhatQ * xhatQ = xhatQ * zhatQ := by
  have h := congrArg (evalFormalAt 1) comm_Zhat_Xhat_hbar
  simpa [zhatQ, xhatQ, zhatHbar, xhatHbar, FormalQuadOp.toWeylQ] using h

theorem weylRelations_pureQ :
    WeylA2InvXParam.WeylRelationsParam (1 : ℚ) xhatQ qhatQ phatQ zhatQ :=
  { bracket_P_X := bracket_Phat_Xhat_Q
    bracket_Z_Q := bracket_Zhat_Qhat_Q
    comm_X_Q := comm_Xhat_Qhat_Q
    comm_P_Z := comm_Phat_Zhat_Q
    comm_P_Q := comm_Phat_Qhat_Q
    comm_Z_X := comm_Zhat_Xhat_Q }

/-! ### Section 4: Localized Involution `tildeTauQ` & Invariance Identities in `WeylA2InvX ℚ` -/

lemma tildeTau_checkWeyl_ok : tildeTauData.checkWeyl kronBX kronBQ = true := by rfl
private lemma tildeTau_checkInvol_ok : tildeTauData.checkInvol kronBX kronBQ = true := by rfl

private lemma tildeTau_fixes_X_ok :
    tildeTauData.checkFixesOp kronBX kronBQ xhatFop = true := by rfl
private lemma tildeTau_fixes_Q_ok :
    tildeTauData.checkFixesOp kronBX kronBQ qhatFop = true := by rfl
private lemma tildeTau_fixes_P_ok :
    tildeTauData.checkFixesOp kronBX kronBQ phatFop = true := by rfl
private lemma tildeTau_fixes_Z_ok :
    tildeTauData.checkFixesOp kronBX kronBQ zhatFop = true := by rfl

noncomputable section

/-- The kernel-verified single-variable localized order-2 involution
    `tildeTauQ : A₂(ℚ)[x⁻¹] →ₐ[ℚ] A₂(ℚ)[x⁻¹]`. -/
def tildeTauQ : WeylA2InvX ℚ →ₐ[ℚ] WeylA2InvX ℚ :=
  tildeTauData.toAlgHom tildeTau_boundOk tildeTau_checkWeyl_ok

theorem tildeTau_Q_X : tildeTauQ WeylA2InvXParam.X = -WeylA2InvXParam.X :=
  tildeTauData.toAlgHom_X tildeTau_boundOk tildeTau_checkWeyl_ok

theorem tildeTau_Q_involutive :
    tildeTauQ.comp tildeTauQ = AlgHom.id ℚ (WeylA2InvX ℚ) :=
  tildeTauData.involutive_of_kron tildeTau_boundOk tildeTau_checkWeyl_ok tildeTau_checkInvol_ok

theorem tildeTau_Q_fixes_Xhat :
    tildeTauQ (WeylA2Param.embedInvX xhatQ) = WeylA2Param.embedInvX xhatQ :=
  tildeTauData.fixes_formalQuadOp_of_kron tildeTau_boundOk Xhat_boundOk
    tildeTau_checkWeyl_ok tildeTau_fixes_X_ok

theorem tildeTau_Q_fixes_Qhat :
    tildeTauQ (WeylA2Param.embedInvX qhatQ) = WeylA2Param.embedInvX qhatQ :=
  tildeTauData.fixes_formalQuadOp_of_kron tildeTau_boundOk Qhat_boundOk
    tildeTau_checkWeyl_ok tildeTau_fixes_Q_ok

theorem tildeTau_Q_fixes_Phat :
    tildeTauQ (WeylA2Param.embedInvX phatQ) = WeylA2Param.embedInvX phatQ :=
  tildeTauData.fixes_formalQuadOp_of_kron tildeTau_boundOk Phat_boundOk
    tildeTau_checkWeyl_ok tildeTau_fixes_P_ok

theorem tildeTau_Q_fixes_Zhat :
    tildeTauQ (WeylA2Param.embedInvX zhatQ) = WeylA2Param.embedInvX zhatQ :=
  tildeTauData.fixes_formalQuadOp_of_kron tildeTau_boundOk Zhat_boundOk
    tildeTau_checkWeyl_ok tildeTau_fixes_Z_ok

/-- Canonical pure-`ℚ` non-surjective Weyl endomorphism `φ_Q : A₂(ℚ) →ₐ[ℚ] A₂(ℚ)`. -/
def dc2EndQ : WeylA2 ℚ →ₐ[ℚ] WeylA2 ℚ :=
  WeylA2Param.liftWeylA2Param xhatQ qhatQ phatQ zhatQ weylRelations_pureQ

/-- Formal-`ħ` all-orders deformation endomorphism `φ_ħ : A₂(ℚ[ħ]) →ₐ[ℚ[ħ]] A₂(ℚ[ħ])`. -/
def dc2EndHbarQ : WeylA2Formal ℚ →ₐ[Polynomial ℚ] WeylA2Formal ℚ :=
  WeylA2Param.liftWeylA2Param xhatHbar qhatHbar phatHbar zhatHbar weylRelations_pureQ_hbar

end

end DC2Minimal.PBW

end

end Papers.dc2_minimal_quadratic
