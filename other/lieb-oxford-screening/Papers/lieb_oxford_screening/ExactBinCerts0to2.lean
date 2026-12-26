module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Local Charge Fluctuations and a Screening Bound for the Lieb-Oxford Constant",
Hexagon 2612.03324v1 (2026), https://hexagonmath.org/2612.03324v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/lieb-oxford-screening/tree/98e163b25435f85fc38aae70f351b424f0ceaa53
-/

public import Papers.lieb_oxford_screening.ExactBinCore

/-!
# Exact Layer-Cake Bin Certificates (Bins 0 to 2)
-/

namespace Papers.lieb_oxford_screening

@[expose] public section

open Real MeasureTheory
open scoped BigOperators

namespace LiebOxford

/-! ### 4. The 10 Exact Layer-Cake Bins (`z ∈ [0.9920, 1.0000]`) and Kernel Step Proofs -/

/-- Layer-cake bin 0 on `[124/125, 993/1000]` matching `lts/run.py` row 0. -/
noncomputable def bin0 : LayerBinData where
  zl := (124 : ℝ) / 125
  zh := (993 : ℝ) / 1000
  wm := (941 : ℝ) / 1000
  a := (24821 : ℝ) / 25000
  ell := (10843 : ℝ) / 10000
  t0 := (151 : ℝ) / 20000
  tauV := (293 : ℝ) / 50000
  tauT := (99 : ℝ) / 50000
  B := (283 : ℝ) / 250
  betaL := (473 : ℝ) / 1000
  rEta := (613 : ℝ) / 20000
  theta := (1913 : ℝ) / 5000
  gammaF := (139 : ℝ) / 200
  D := (1404087 : ℝ) / 1000000
  cDip := (97 : ℝ) / 2500
  cStar := (130159 : ℝ) / 1000
  Lb0 := (2340267 : ℝ) / 1000000
  Lb1 := (440129 : ℝ) / 250000
  Lb2 := (1359361 : ℝ) / 1000000
  Lb3 := (999851 : ℝ) / 1000000
  Lb4 := (322781 : ℝ) / 500000
  pStarHi := (8409066253 : ℝ) / 5000000
  logC0 := (222041 : ℝ) / 500000
  j1 := (846761 : ℝ) / 500000
  j0 := (115329 : ℝ) / 100000
  sqA0k := (26134189 : ℝ) / 20000000
  sqA2k := (53480719 : ℝ) / 100000000
  sqJ1 := (110277523 : ℝ) / 100000000

private lemma bin0_log_ladder :
    Real.log (1 / (1 - bin0.etaB (1 - bin0.t0))) ≤ bin0.Lb0 ∧
    Real.log (1 / (1 - bin0.etaB (95 / 100))) ≤ bin0.Lb1 ∧
    Real.log (1 / (1 - bin0.etaB (90 / 100))) ≤ bin0.Lb2 ∧
    Real.log (1 / (1 - bin0.etaB (83 / 100))) ≤ bin0.Lb3 ∧
    Real.log (1 / (1 - bin0.etaB (72 / 100))) ≤ bin0.Lb4 :=
  ⟨log_le_of_expTaylor5_sq6 ((10372434561 : ℝ) / 10000000000) ((336210621 : ℝ) / 312500000)
  ((11575048363 : ℝ) / 10000000000) ((669908723 : ℝ) / 500000000) ((8975553943 : ℝ) / 5000000000)
  ((32224227433 : ℝ) / 10000000000)
      (by dsimp only [bin0, LayerBinData.etaB]; norm_num1) (by dsimp only [bin0]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin0, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin0, LayerBinData.etaB]; norm_num1),
   log_le_of_expTaylor5_sq6 ((10278899023 : ℝ) / 10000000000) ((165087133 : ℝ) / 156250000)
   ((11163140703 : ℝ) / 10000000000) ((2492314207 : ℝ) / 2000000000) ((7764537633 : ℝ) / 5000000000)
   ((24115217861 : ℝ) / 10000000000)
      (by dsimp only [bin0, LayerBinData.etaB]; norm_num1) (by dsimp only [bin0]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin0, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin0, LayerBinData.etaB]; norm_num1),
   log_le_of_expTaylor5_sq6 ((5107335951 : ℝ) / 5000000000) ((5216976103 : ℝ) / 5000000000)
   ((10886735863 : ℝ) / 10000000000) ((474084071 : ℝ) / 400000000) ((438975989 : ℝ) / 312500000)
   ((19732471697 : ℝ) / 10000000000)
      (by dsimp only [bin0, LayerBinData.etaB]; norm_num1) (by dsimp only [bin0]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin0, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin0, LayerBinData.etaB]; norm_num1),
   log_le_of_expTaylor5_sq6 ((10157453437 : ℝ) / 10000000000) ((644836627 : ℝ) / 625000000)
   ((10644845453 : ℝ) / 10000000000) ((11331273471 : ℝ) / 10000000000) ((12839775847 : ℝ) /
   10000000000) ((824299219 : ℝ) / 500000000)
      (by dsimp only [bin0, LayerBinData.etaB]; norm_num1) (by dsimp only [bin0]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin0, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin0, LayerBinData.etaB]; norm_num1),
   log_le_of_expTaylor5_sq6 ((2020275901 : ℝ) / 2000000000) ((1020378679 : ℝ) / 1000000000)
   ((2082345297 : ℝ) / 2000000000) ((10840404839 : ℝ) / 10000000000) ((11751437707 : ℝ) /
   10000000000) ((6904814409 : ℝ) / 5000000000)
      (by dsimp only [bin0, LayerBinData.etaB]; norm_num1) (by dsimp only [bin0]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin0, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin0, LayerBinData.etaB]; norm_num1)⟩

private lemma bin0_ladder_P :
    (((3 / (4 * bin0.t0)) / 3) * ((6 / 5 : ℝ) / ((95 / 100 : ℝ) * bin0.rEta) +
      bin0.ladderC (1 - bin0.t0) bin0.Lb0) ≤ bin0.pStarHi) ∧
    (((3 / (4 * bin0.t0)) / 3) * ((6 / 5 : ℝ) / ((90 / 100 : ℝ) * bin0.rEta) +
      bin0.ladderC (95 / 100) bin0.Lb1) ≤ bin0.pStarHi) ∧
    (((3 * (bin0.dMin (90 / 100) - bin0.t0) / bin0.dMin (90 / 100) ^ 2) / 3) *
      ((6 / 5 : ℝ) / ((83 / 100 : ℝ) * bin0.rEta) + bin0.ladderC (90 / 100) bin0.Lb2) ≤
      bin0.pStarHi) ∧
    (((3 * (bin0.dMin (83 / 100) - bin0.t0) / bin0.dMin (83 / 100) ^ 2) / 3) *
      ((6 / 5 : ℝ) / ((72 / 100 : ℝ) * bin0.rEta) + bin0.ladderC (83 / 100) bin0.Lb3) ≤
      bin0.pStarHi) ∧
    (((3 * (bin0.dMin (72 / 100) - bin0.t0) / bin0.dMin (72 / 100) ^ 2) / 3) *
      ((6 / 5 : ℝ) / (bin0.mMin * bin0.rEta) + bin0.ladderC (72 / 100) bin0.Lb4) ≤
        bin0.pStarHi) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold LayerBinData.ladderC
    exact ladder_level_bound
      (by
        dsimp only [bin0]; norm_num1)
      (by
        dsimp only [bin0]; norm_num1)
      (by
        dsimp only [bin0, LayerBinData.etaB]; norm_num1)
  · unfold LayerBinData.ladderC
    exact ladder_level_bound
      (by
        dsimp only [bin0]; norm_num1)
      (by
        dsimp only [bin0]; norm_num1)
      (by
        dsimp only [bin0, LayerBinData.etaB]; norm_num1)
  · unfold LayerBinData.ladderC
    exact ladder_level_bound
      (by
        dsimp only [bin0, LayerBinData.dMin]; norm_num1)
      (by
        dsimp only [bin0, LayerBinData.dMin]; norm_num1)
      (by
        dsimp only [bin0, LayerBinData.dMin, LayerBinData.etaB]; norm_num1)
  · unfold LayerBinData.ladderC
    exact ladder_level_bound
      (by
        dsimp only [bin0, LayerBinData.dMin]; norm_num1)
      (by
        dsimp only [bin0, LayerBinData.dMin]; norm_num1)
      (by
        dsimp only [bin0, LayerBinData.dMin, LayerBinData.etaB]; norm_num1)
  · unfold LayerBinData.ladderC
    exact ladder_level_bound
      (by
        dsimp only [bin0, LayerBinData.dMin]; norm_num1)
      (by
        dsimp only [bin0, LayerBinData.dMin, LayerBinData.mMin]; norm_num1)
      (by
        dsimp only [bin0, LayerBinData.dMin, LayerBinData.mMin, LayerBinData.etaB]; norm_num1)

private lemma bin0_log_transport :
    Real.log bin0.c0m ≤ bin0.logC0 ∧
    Real.log (bin0.c0m / bin0.b0m) ≤ bin0.j1 ∧
    Real.log (1 + 2 * bin0.ell) ≤ bin0.j0 :=
  ⟨log_le_of_expTaylor5_sq6 ((10069629103 : ℝ) / 10000000000) ((10139743027 : ℝ) / 10000000000)
  ((2056287773 : ℝ) / 2000000000) ((10570798513 : ℝ) / 10000000000) ((279354453 : ℝ) / 250000000)
  ((2497245133 : ℝ) / 2000000000)
      (by dsimp only [bin0, LayerBinData.c0m, LayerBinData.rLow]; norm_num1)
        (by dsimp only [bin0]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin0, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin0, LayerBinData.c0m, LayerBinData.rLow]; norm_num1),
   log_le_of_expTaylor5_sq6 ((5134072447 : ℝ) / 5000000000) ((2635869989 : ℝ) / 2500000000)
   ((5558248479 : ℝ) / 5000000000) ((12357650461 : ℝ) / 10000000000) ((15271152491 : ℝ) /
   10000000000) ((291510123 : ℝ) / 125000000)
      (by dsimp only [bin0, LayerBinData.c0m, LayerBinData.rLow,
        LayerBinData.b0m]; norm_num1) (by dsimp only [bin0]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin0, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin0, LayerBinData.c0m, LayerBinData.rLow, LayerBinData.b0m]; norm_num1),
   log_le_of_expTaylor5_sq6 ((10181834989 : ℝ) / 10000000000) ((5183488187 : ℝ) / 5000000000)
   ((10747419913 : ℝ) / 10000000000) ((5775351739 : ℝ) / 5000000000) ((13341875083 : ℝ) /
   10000000000) ((17800563073 : ℝ) / 10000000000)
      (by dsimp only [bin0]; norm_num1) (by dsimp only [bin0]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin0, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin0]; norm_num1)⟩

private lemma bin0_envelopes_and_sqrts :
    A0New bin0.D bin0.b0m bin0.c0m ≤ bin0.A0Hi ∧
    A2New bin0.D bin0.b2m ≤ bin0.A2Hi ∧
    Real.sqrt (bin0.A0Hi / bin0.k) ≤ bin0.sqA0k ∧
    Real.sqrt (bin0.A2Hi / bin0.k) ≤ bin0.sqA2k ∧
    Real.sqrt ((1 + 3 * bin0.j1) / 5) ≤ bin0.sqJ1 := by
  have hD_pos : 0 < bin0.D := by dsimp only [bin0]; norm_num1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold LayerBinData.A0Hi
    exact A0New_le_rational_bound hD_pos
      (by dsimp only [bin0, LayerBinData.b0m]; norm_num1)
      (by dsimp only [bin0, LayerBinData.b0m]; norm_num1)
      (by dsimp only [bin0, LayerBinData.c0m, LayerBinData.rLow]; norm_num1)
      s3LoCert_pos s3LoCert_le_sqrt3 M0Const_le_M0HiCert bin0_log_transport.1
  · unfold LayerBinData.A2Hi
    exact A2New_le_rational_bound hD_pos
      (by dsimp only [bin0, LayerBinData.b2m]; norm_num1)
      (by dsimp only [bin0, LayerBinData.b2m]; norm_num1)
      s3LoCert_pos s3LoCert_le_sqrt3
  · rw [A0Hi_div_k_eq bin0 hD_pos.ne']
    exact sqrt_le_of_le_sq (by dsimp only [bin0]; norm_num1)
      (by dsimp only [bin0, LayerBinData.b0m, s3LoCert, M0HiCert]; norm_num1)
  · rw [A2Hi_div_k_eq bin0 hD_pos.ne']
    exact sqrt_le_of_le_sq (by dsimp only [bin0]; norm_num1)
      (by dsimp only [bin0, LayerBinData.b2m, s3LoCert]; norm_num1)
  · exact sqrt_le_of_le_sq (by dsimp only [bin0]; norm_num1) (by dsimp only [bin0]; norm_num1)

theorem bin0_valid : BinCertificateValid bin0 := by
  have hz : 0 < bin0.zl ∧ bin0.zl < bin0.zh ∧ bin0.zh ≤ 1 :=
    ⟨by dsimp only [bin0]; norm_num1,
    by dsimp only [bin0]; norm_num1,
    by dsimp only [bin0]; norm_num1⟩
  have hgeom : 0 < bin0.a ∧ bin0.a < 1 ∧ 1 < bin0.ell ∧ bin0.ell < bin0.D ∧ bin0.ell < bin0.B ∧
    bin0.D ^ 2 ≤ 2 * bin0.a ^ 2 :=
    ⟨by dsimp only [bin0]; norm_num1,
      by dsimp only [bin0]; norm_num1,
      by dsimp only [bin0]; norm_num1,
      by dsimp only [bin0]; norm_num1,
      by dsimp only [bin0]; norm_num1,
      by dsimp only [bin0]; norm_num1⟩
  have hpos : 0 < bin0.t0 ∧ bin0.t0 < (1 : ℝ) / 3 ∧ 0 < bin0.tauV ∧ 0 < bin0.tauT ∧ 0 < bin0.betaL ∧
      0 < bin0.rEta ∧ 0 < bin0.theta ∧ bin0.theta < 1 ∧ 0 < bin0.gammaF :=
    ⟨by dsimp only [bin0]; norm_num1,
      by dsimp only [bin0]; norm_num1,
      by dsimp only [bin0]; norm_num1,
      by dsimp only [bin0]; norm_num1,
      by dsimp only [bin0]; norm_num1,
      by dsimp only [bin0]; norm_num1,
      by dsimp only [bin0]; norm_num1,
      by dsimp only [bin0]; norm_num1,
      by dsimp only [bin0]; norm_num1⟩
  have hpLo : 0 < bin0.pLo := by
    dsimp only [bin0, LayerBinData.pLo, LayerBinData.k, LayerBinData.ul]; norm_num1
  have hb0Lo : 0 < bin0.b0Lo := by dsimp only [bin0, LayerBinData.b0Lo, eps0Cert]; norm_num1
  have hP := bin0_ladder_P
  have hE := bin0_envelopes_and_sqrts
  exact {
    z_range := hz
    w_range := ⟨by dsimp only [bin0]; norm_num1, by dsimp only [bin0]; norm_num1⟩
    geom := hgeom
    pos_params := hpos
    pLo_pos := hpLo
    dip_valid := ⟨by dsimp only [bin0]; norm_num1,
      by dsimp only [bin0]; norm_num1,
      by dsimp only [bin0]; norm_num1,
      by dsimp only [bin0, LayerBinData.etaV]; norm_num1⟩
    rLow_pos := by dsimp only [bin0, LayerBinData.rLow]; norm_num1
    ladder_cuts := ⟨by dsimp only [bin0, LayerBinData.mMin]; norm_num1,
      by norm_num1,
      by norm_num1,
      by norm_num1,
      by dsimp only [bin0]; norm_num1⟩
    eta_lt_one := ⟨by dsimp only [bin0, LayerBinData.etaB]; norm_num1,
      by dsimp only [bin0, LayerBinData.etaB]; norm_num1,
      by dsimp only [bin0, LayerBinData.etaB]; norm_num1,
      by dsimp only [bin0, LayerBinData.etaB]; norm_num1,
      by dsimp only [bin0, LayerBinData.etaB]; norm_num1⟩
    log_ladder := bin0_log_ladder
    ladder_dMin := ⟨by dsimp only [bin0, LayerBinData.dMin]; norm_num1,
      by dsimp only [bin0, LayerBinData.dMin]; norm_num1,
      by dsimp only [bin0, LayerBinData.dMin]; norm_num1⟩
    P0_le := hP.1
    P1_le := hP.2.1
    P2_le := hP.2.2.1
    P3_le := hP.2.2.2.1
    P4_le := hP.2.2.2.2
    transport_domain := ⟨by dsimp only [bin0, LayerBinData.b0m]; norm_num1,
      by dsimp only [bin0, LayerBinData.b0m]; norm_num1,
      by dsimp only [bin0, LayerBinData.c0m, LayerBinData.rLow]; norm_num1⟩
    log_transport := bin0_log_transport
    A0_bound := hE.1
    A2_bound := hE.2.1
    sqrt_bounds := ⟨hE.2.2.1, hE.2.2.2.1, hE.2.2.2.2⟩
    b0Lo_pos := hb0Lo
    walls_pos := walls_pos_of_basic bin0 hz.1 hz.2.1 (lt_trans
      (lt_trans zero_lt_one hgeom.2.2.1) hgeom.2.2.2.1)
      hgeom.2.2.1 (lt_trans (lt_trans zero_lt_one hgeom.2.2.1) hgeom.2.2.2.2.1)
      hpos.2.2.1 hpos.2.2.2.1 hpos.2.2.2.2.1 hpos.2.2.2.2.2.2.1 hpos.2.2.2.2.2.2.2.1
      hpLo (by dsimp only [bin0]; norm_num1) (by dsimp only [bin0]; norm_num1)
        (by dsimp only [bin0]; norm_num1) hb0Lo
  }

private lemma bin0_cI_and_cL :
    ((45600497207128156855804932571 : ℝ) / 1000000000000000000000000000000) ≤ bin0.cILo ∧
    ((1106988142922328389 : ℝ) / 250000000000000) ≤ bin0.cLHi ∧
    bin0.cLHi ≤ ((4427952571689314430179307892514321 : ℝ) / 1000000000000000000000000000000) ∧
    ((201697472454102219 : ℝ) / 200000000000000) ≤ bin0.CXHi ∧
    bin0.CXHi ≤ ((126060920283813887 : ℝ) / 125000000000000) ∧
    ((368893391077219 : ℝ) / 1000000000000000) ≤ bin0.b0Lo := by
  have hcI : ((45600497207128156855804932571 : ℝ) / 1000000000000000000000000000000) ≤ bin0.cILo :=
    cILo_ge_of_bounds bin0 ((11084256844278022439110374889 : ℝ) /
      250000000000000000000000000000) (by dsimp only [bin0]; norm_num1)
      (by dsimp only [bin0, LayerBinData.pLo, LayerBinData.k, LayerBinData.ul]; norm_num1)
      (by dsimp only [bin0]; norm_num1)
  have hCX_lo : ((201697472454102219 : ℝ) / 200000000000000) ≤ bin0.CXHi := by
    dsimp only [bin0, LayerBinData.CXHi, LayerBinData.k, LayerBinData.ul]; norm_num1
  have hCX_hi30 : bin0.CXHi ≤ ((1008487362270511095936807978878803 : ℝ) /
    1000000000000000000000000000000) := by
    dsimp only [bin0, LayerBinData.CXHi, LayerBinData.k, LayerBinData.ul]; norm_num1
  have hCX_hi15 : bin0.CXHi ≤ ((126060920283813887 : ℝ) /
    125000000000000) := le_trans hCX_hi30 (by norm_num1)
  have hxL_lo : ((274417951165509 : ℝ) / 62500000000000) ≤ bin0.xLHi := by
    dsimp only [bin0, LayerBinData.xLHi, LayerBinData.b0Lo, eps0Cert]; norm_num1
  have hxL_hi30 : bin0.xLHi ≤ ((2195343609324072431334574813841 : ℝ) /
    500000000000000000000000000000) := by
    dsimp only [bin0, LayerBinData.xLHi, LayerBinData.b0Lo, eps0Cert]; norm_num1
  have hcL := cLHi_bounds_of_factors bin0 ((1106988142922328389 : ℝ) /
    250000000000000) ((4427952571689314430179307892514321 : ℝ) / 1000000000000000000000000000000)
    (by norm_num1) hCX_lo hCX_hi30 (by norm_num1) hxL_lo hxL_hi30 (by norm_num1) (by norm_num1)
  have hb0 : ((368893391077219 : ℝ) / 1000000000000000) ≤ bin0.b0Lo := by
    dsimp only [bin0, LayerBinData.b0Lo, eps0Cert]; norm_num1
  exact ⟨hcI, hcL.1, hcL.2, hCX_lo, hCX_hi15, hb0⟩

private lemma bin0_Hv_and_HT :
    bin0.Hv ≤ ((2474036161 : ℝ) / 200000) ∧
    bin0.HTHi ≤ ((4376292333 : ℝ) / 1000000) := by
  have hCL := bin0_cI_and_cL
  have hHv : bin0.Hv ≤ ((2474036161 : ℝ) / 200000) :=
    Hv_le_of_bounds bin0 ((838609460126391 : ℝ) / 250000000000) ((515892726300981 : ℝ) /
    500000000000) ((1250589197336723 : ℝ) / 500000000000)
      (by dsimp only [bin0, LayerBinData.F0]; norm_num1)
      (by dsimp only [bin0, LayerBinData.CE, LayerBinData.k]; norm_num1)
      (by dsimp only [bin0, LayerBinData.Bv, LayerBinData.Tosc, sq1140Cert]; norm_num1)
      (by norm_num1)
  have hxT : bin0.xTHi ≤ ((1795855406100193 : ℝ) / 500000000000000) :=
    xTHi_le_of_bounds bin0 ((368893391077219 : ℝ) / 1000000000000000) ((471657720862027 : ℝ) /
    1000000000000000)
      (by dsimp only [bin0, LayerBinData.uh]; norm_num1) (by dsimp only [bin0]; norm_num1)
        (by dsimp only [bin0]; norm_num1)
      (by norm_num1) hCL.2.2.2.2.2 (by norm_num1)
      (by dsimp only [bin0, LayerBinData.CTsqHi, eps0Cert]; norm_num1)
      (by dsimp only [bin0, LayerBinData.uh]; norm_num1)
  have hHT : bin0.HTHi ≤ ((4376292333 : ℝ) / 1000000) :=
    HTHi_le_of_bounds bin0 ((7300213167 : ℝ) / 100000000000) ((377012183582627 : ℝ) / 500000000000)
      ((126060920283813887 : ℝ) / 125000000000000) ((1795855406100193 : ℝ) / 500000000000000)
      (by dsimp only [bin0, LayerBinData.pHi, LayerBinData.k, LayerBinData.uh]; norm_num1)
      (by dsimp only [bin0, LayerBinData.BTHi, LayerBinData.k, sq32Cert]; norm_num1)
      (le_trans (by norm_num1) hCL.2.2.2.1) hCL.2.2.2.2.1
      (by norm_num1) hxT (by norm_num1)
  exact ⟨hHv, hHT⟩

theorem bin0_wall_and_delta_bounds :
    (45600497207 : ℝ) / 1000000000000 ≤ bin0.cILo ∧
    bin0.Hv ≤ (2474036161 : ℝ) / 200000 ∧
    bin0.HTHi ≤ (4376292333 : ℝ) / 1000000 ∧
    bin0.cLHi ≤ (1106988143 : ℝ) / 250000 ∧
    binDeltaLoNat 0 ≤ bin0.exactDelta ∧
    bin0.exactPhiV ≤ (29022347 : ℝ) / 500000000000 ∧
    bin0.exactCT ≤ (20846897 : ℝ) / 1000000000000 := by
  have hCL := bin0_cI_and_cL
  have hHT := bin0_Hv_and_HT
  have hcL_pos : 0 < bin0.cLHi := lt_of_lt_of_le (by norm_num1) hCL.2.1
  refine ⟨le_trans (by norm_num1) hCL.1, hHT.1, hHT.2, le_trans hCL.2.2.1 (by norm_num1), ?_, ?_,
    ?_⟩
  · exact exactDelta_ge_of_bounds bin0
      (by dsimp only [bin0]; norm_num1) (by dsimp only [bin0, LayerBinData.W0]; norm_num1)
      (by norm_num1) hCL.1 hcL_pos hCL.2.2.1
      (by simp only [bin0, binDeltaLoNat, LayerBinData.W0]; norm_num1)
  · exact exactPhiV_le_of_bounds bin0
      (by dsimp only [bin0]; norm_num1) (by dsimp only [bin0, LayerBinData.W2]; norm_num1)
      (by norm_num1) hHT.1 (by norm_num1) hCL.2.1
      (by dsimp only [bin0, LayerBinData.W2]; norm_num1)
  · exact exactCT_le_of_bounds bin0
      (by dsimp only [bin0]; norm_num1) (by dsimp only [bin0, LayerBinData.W0]; norm_num1)
      (by norm_num1) hHT.2 (by norm_num1) hCL.2.1
      (by dsimp only [bin0, LayerBinData.W0]; norm_num1)

/-- Layer-cake bin 1 on `[993/1000, 497/500]` matching `lts/run.py` row 1. -/
noncomputable def bin1 : LayerBinData where
  zl := (993 : ℝ) / 1000
  zh := (497 : ℝ) / 500
  wm := 1
  a := (12399 : ℝ) / 12500
  ell := (10887 : ℝ) / 10000
  t0 := (43 : ℝ) / 6250
  tauV := (319 : ℝ) / 50000
  tauT := (4 : ℝ) / 3125
  B := (11423 : ℝ) / 10000
  betaL := (441 : ℝ) / 1000
  rEta := (3351 : ℝ) / 100000
  theta := (1727 : ℝ) / 5000
  gammaF := (78 : ℝ) / 125
  D := (701393 : ℝ) / 500000
  cDip := (4243 : ℝ) / 100000
  cStar := (14576 : ℝ) / 125
  Lb0 := (565601 : ℝ) / 250000
  Lb1 := (42841 : ℝ) / 25000
  Lb2 := (133093 : ℝ) / 100000
  Lb3 := (245719 : ℝ) / 250000
  Lb4 := (636563 : ℝ) / 1000000
  pStarHi := (168670434389 : ℝ) / 100000000
  logC0 := (440859 : ℝ) / 1000000
  j1 := (845593 : ℝ) / 500000
  j0 := (36127 : ℝ) / 31250
  sqA0k := (6524971 : ℝ) / 5000000
  sqA2k := (26715569 : ℝ) / 50000000
  sqJ1 := (27553489 : ℝ) / 25000000

private lemma bin1_log_ladder :
    Real.log (1 / (1 - bin1.etaB (1 - bin1.t0))) ≤ bin1.Lb0 ∧
    Real.log (1 / (1 - bin1.etaB (95 / 100))) ≤ bin1.Lb1 ∧
    Real.log (1 / (1 - bin1.etaB (90 / 100))) ≤ bin1.Lb2 ∧
    Real.log (1 / (1 - bin1.etaB (83 / 100))) ≤ bin1.Lb3 ∧
    Real.log (1 / (1 - bin1.etaB (72 / 100))) ≤ bin1.Lb4 :=
  ⟨log_le_of_expTaylor5_sq6 ((5179911517 : ℝ) / 5000000000) ((10732593329 : ℝ) / 10000000000)
  ((2879713989 : ℝ) / 2500000000) ((13268404253 : ℝ) / 10000000000) ((8802527571 : ℝ) / 5000000000)
  ((6198759331 : ℝ) / 2000000000)
      (by dsimp only [bin1, LayerBinData.etaB]; norm_num1) (by dsimp only [bin1]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin1, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin1, LayerBinData.etaB]; norm_num1),
   log_le_of_expTaylor5_sq6 ((1283921641 : ℝ) / 1250000000) ((10550110593 : ℝ) / 10000000000)
   ((1391310419 : ℝ) / 1250000000) ((3097191491 : ℝ) / 2500000000) ((15348152211 : ℝ) / 10000000000)
   ((23556577629 : ℝ) / 10000000000)
      (by dsimp only [bin1, LayerBinData.etaB]; norm_num1) (by dsimp only [bin1]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin1, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin1, LayerBinData.etaB]; norm_num1),
   log_le_of_expTaylor5_sq6 ((5105067601 : ℝ) / 5000000000) ((2606171521 : ℝ) / 2500000000)
   ((5433703997 : ℝ) / 5000000000) ((236201113 : ℝ) / 200000000) ((2789548289 : ℝ) / 2000000000)
   ((19453949141 : ℝ) / 10000000000)
      (by dsimp only [bin1, LayerBinData.etaB]; norm_num1) (by dsimp only [bin1]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin1, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin1, LayerBinData.etaB]; norm_num1),
   log_le_of_expTaylor5_sq6 ((10154759689 : ℝ) / 10000000000) ((5155957217 : ℝ) / 5000000000)
   ((10633557929 : ℝ) / 10000000000) ((5653627711 : ℝ) / 5000000000) ((12785402517 : ℝ) /
   10000000000) ((2043331469 : ℝ) / 1250000000)
      (by dsimp only [bin1, LayerBinData.etaB]; norm_num1) (by dsimp only [bin1]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin1, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin1, LayerBinData.etaB]; norm_num1),
   log_le_of_expTaylor5_sq6 ((1262494907 : ℝ) / 1250000000) ((10200917697 : ℝ) / 10000000000)
   ((5202936093 : ℝ) / 5000000000) ((2165643519 : ℝ) / 2000000000) ((2931257407 : ℝ) / 2500000000)
   ((13747631977 : ℝ) / 10000000000)
      (by dsimp only [bin1, LayerBinData.etaB]; norm_num1) (by dsimp only [bin1]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin1, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin1, LayerBinData.etaB]; norm_num1)⟩

private lemma bin1_ladder_P :
    (((3 / (4 * bin1.t0)) / 3) * ((6 / 5 : ℝ) / ((95 / 100 : ℝ) * bin1.rEta) +
      bin1.ladderC (1 - bin1.t0) bin1.Lb0) ≤ bin1.pStarHi) ∧
    (((3 / (4 * bin1.t0)) / 3) * ((6 / 5 : ℝ) / ((90 / 100 : ℝ) * bin1.rEta) +
      bin1.ladderC (95 / 100) bin1.Lb1) ≤ bin1.pStarHi) ∧
    (((3 * (bin1.dMin (90 / 100) - bin1.t0) / bin1.dMin (90 / 100) ^ 2) / 3) *
      ((6 / 5 : ℝ) / ((83 / 100 : ℝ) * bin1.rEta) + bin1.ladderC (90 / 100) bin1.Lb2) ≤
      bin1.pStarHi) ∧
    (((3 * (bin1.dMin (83 / 100) - bin1.t0) / bin1.dMin (83 / 100) ^ 2) / 3) *
      ((6 / 5 : ℝ) / ((72 / 100 : ℝ) * bin1.rEta) + bin1.ladderC (83 / 100) bin1.Lb3) ≤
      bin1.pStarHi) ∧
    (((3 * (bin1.dMin (72 / 100) - bin1.t0) / bin1.dMin (72 / 100) ^ 2) / 3) *
      ((6 / 5 : ℝ) / (bin1.mMin * bin1.rEta) + bin1.ladderC (72 / 100) bin1.Lb4) ≤
        bin1.pStarHi) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold LayerBinData.ladderC
    exact ladder_level_bound
      (by
        dsimp only [bin1]; norm_num1)
      (by
        dsimp only [bin1]; norm_num1)
      (by
        dsimp only [bin1, LayerBinData.etaB]; norm_num1)
  · unfold LayerBinData.ladderC
    exact ladder_level_bound
      (by
        dsimp only [bin1]; norm_num1)
      (by
        dsimp only [bin1]; norm_num1)
      (by
        dsimp only [bin1, LayerBinData.etaB]; norm_num1)
  · unfold LayerBinData.ladderC
    exact ladder_level_bound
      (by
        dsimp only [bin1, LayerBinData.dMin]; norm_num1)
      (by
        dsimp only [bin1, LayerBinData.dMin]; norm_num1)
      (by
        dsimp only [bin1, LayerBinData.dMin, LayerBinData.etaB]; norm_num1)
  · unfold LayerBinData.ladderC
    exact ladder_level_bound
      (by
        dsimp only [bin1, LayerBinData.dMin]; norm_num1)
      (by
        dsimp only [bin1, LayerBinData.dMin]; norm_num1)
      (by
        dsimp only [bin1, LayerBinData.dMin, LayerBinData.etaB]; norm_num1)
  · unfold LayerBinData.ladderC
    exact ladder_level_bound
      (by
        dsimp only [bin1, LayerBinData.dMin]; norm_num1)
      (by
        dsimp only [bin1, LayerBinData.dMin, LayerBinData.mMin]; norm_num1)
      (by
        dsimp only [bin1, LayerBinData.dMin, LayerBinData.mMin, LayerBinData.etaB]; norm_num1)

private lemma bin1_log_transport :
    Real.log bin1.c0m ≤ bin1.logC0 ∧
    Real.log (bin1.c0m / bin1.b0m) ≤ bin1.j1 ∧
    Real.log (1 + 2 * bin1.ell) ≤ bin1.j0 :=
  ⟨log_le_of_expTaylor5_sq6 ((314660063 : ℝ) / 312500000) ((10138721817 : ℝ) / 10000000000)
  ((1284921001 : ℝ) / 1250000000) ((1320817583 : ℝ) / 1250000000) ((139564727 : ℝ) / 125000000)
  ((6233060167 : ℝ) / 5000000000)
      (by dsimp only [bin1, LayerBinData.c0m, LayerBinData.rLow]; norm_num1)
        (by dsimp only [bin1]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin1, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin1, LayerBinData.c0m, LayerBinData.rLow]; norm_num1),
   log_le_of_expTaylor5_sq6 ((10267770113 : ℝ) / 10000000000) ((10542710309 : ℝ) / 10000000000)
   ((2222974813 : ℝ) / 2000000000) ((3088510637 : ℝ) / 2500000000) ((15262236727 : ℝ) / 10000000000)
   ((23293586991 : ℝ) / 10000000000)
      (by dsimp only [bin1, LayerBinData.c0m, LayerBinData.rLow,
        LayerBinData.b0m]; norm_num1) (by dsimp only [bin1]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin1, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin1, LayerBinData.c0m, LayerBinData.rLow, LayerBinData.b0m]; norm_num1),
   log_le_of_expTaylor5_sq6 ((10182276317 : ℝ) / 10000000000) ((10367875099 : ℝ) / 10000000000)
   ((5374641703 : ℝ) / 5000000000) ((5777354687 : ℝ) / 5000000000) ((13351130871 : ℝ) / 10000000000)
   ((17825269553 : ℝ) / 10000000000)
      (by dsimp only [bin1]; norm_num1) (by dsimp only [bin1]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin1, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin1]; norm_num1)⟩

private lemma bin1_envelopes_and_sqrts :
    A0New bin1.D bin1.b0m bin1.c0m ≤ bin1.A0Hi ∧
    A2New bin1.D bin1.b2m ≤ bin1.A2Hi ∧
    Real.sqrt (bin1.A0Hi / bin1.k) ≤ bin1.sqA0k ∧
    Real.sqrt (bin1.A2Hi / bin1.k) ≤ bin1.sqA2k ∧
    Real.sqrt ((1 + 3 * bin1.j1) / 5) ≤ bin1.sqJ1 := by
  have hD_pos : 0 < bin1.D := by dsimp only [bin1]; norm_num1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold LayerBinData.A0Hi
    exact A0New_le_rational_bound hD_pos
      (by dsimp only [bin1, LayerBinData.b0m]; norm_num1)
      (by dsimp only [bin1, LayerBinData.b0m]; norm_num1)
      (by dsimp only [bin1, LayerBinData.c0m, LayerBinData.rLow]; norm_num1)
      s3LoCert_pos s3LoCert_le_sqrt3 M0Const_le_M0HiCert bin1_log_transport.1
  · unfold LayerBinData.A2Hi
    exact A2New_le_rational_bound hD_pos
      (by dsimp only [bin1, LayerBinData.b2m]; norm_num1)
      (by dsimp only [bin1, LayerBinData.b2m]; norm_num1)
      s3LoCert_pos s3LoCert_le_sqrt3
  · rw [A0Hi_div_k_eq bin1 hD_pos.ne']
    exact sqrt_le_of_le_sq (by dsimp only [bin1]; norm_num1)
      (by dsimp only [bin1, LayerBinData.b0m, s3LoCert, M0HiCert]; norm_num1)
  · rw [A2Hi_div_k_eq bin1 hD_pos.ne']
    exact sqrt_le_of_le_sq (by dsimp only [bin1]; norm_num1)
      (by dsimp only [bin1, LayerBinData.b2m, s3LoCert]; norm_num1)
  · exact sqrt_le_of_le_sq (by dsimp only [bin1]; norm_num1) (by dsimp only [bin1]; norm_num1)

theorem bin1_valid : BinCertificateValid bin1 := by
  have hz : 0 < bin1.zl ∧ bin1.zl < bin1.zh ∧ bin1.zh ≤ 1 :=
    ⟨by dsimp only [bin1]; norm_num1,
    by dsimp only [bin1]; norm_num1,
    by dsimp only [bin1]; norm_num1⟩
  have hgeom : 0 < bin1.a ∧ bin1.a < 1 ∧ 1 < bin1.ell ∧ bin1.ell < bin1.D ∧ bin1.ell < bin1.B ∧
    bin1.D ^ 2 ≤ 2 * bin1.a ^ 2 :=
    ⟨by dsimp only [bin1]; norm_num1,
      by dsimp only [bin1]; norm_num1,
      by dsimp only [bin1]; norm_num1,
      by dsimp only [bin1]; norm_num1,
      by dsimp only [bin1]; norm_num1,
      by dsimp only [bin1]; norm_num1⟩
  have hpos : 0 < bin1.t0 ∧ bin1.t0 < (1 : ℝ) / 3 ∧ 0 < bin1.tauV ∧ 0 < bin1.tauT ∧ 0 < bin1.betaL ∧
      0 < bin1.rEta ∧ 0 < bin1.theta ∧ bin1.theta < 1 ∧ 0 < bin1.gammaF :=
    ⟨by dsimp only [bin1]; norm_num1,
      by dsimp only [bin1]; norm_num1,
      by dsimp only [bin1]; norm_num1,
      by dsimp only [bin1]; norm_num1,
      by dsimp only [bin1]; norm_num1,
      by dsimp only [bin1]; norm_num1,
      by dsimp only [bin1]; norm_num1,
      by dsimp only [bin1]; norm_num1,
      by dsimp only [bin1]; norm_num1⟩
  have hpLo : 0 < bin1.pLo := by
    dsimp only [bin1, LayerBinData.pLo, LayerBinData.k, LayerBinData.ul]; norm_num1
  have hb0Lo : 0 < bin1.b0Lo := by dsimp only [bin1, LayerBinData.b0Lo, eps0Cert]; norm_num1
  have hP := bin1_ladder_P
  have hE := bin1_envelopes_and_sqrts
  exact {
    z_range := hz
    w_range := ⟨by dsimp only [bin1]; norm_num1, by dsimp only [bin1]; norm_num1⟩
    geom := hgeom
    pos_params := hpos
    pLo_pos := hpLo
    dip_valid := ⟨by dsimp only [bin1]; norm_num1,
      by dsimp only [bin1]; norm_num1,
      by dsimp only [bin1]; norm_num1,
      by dsimp only [bin1, LayerBinData.etaV]; norm_num1⟩
    rLow_pos := by dsimp only [bin1, LayerBinData.rLow]; norm_num1
    ladder_cuts := ⟨by dsimp only [bin1, LayerBinData.mMin]; norm_num1,
      by norm_num1,
      by norm_num1,
      by norm_num1,
      by dsimp only [bin1]; norm_num1⟩
    eta_lt_one := ⟨by dsimp only [bin1, LayerBinData.etaB]; norm_num1,
      by dsimp only [bin1, LayerBinData.etaB]; norm_num1,
      by dsimp only [bin1, LayerBinData.etaB]; norm_num1,
      by dsimp only [bin1, LayerBinData.etaB]; norm_num1,
      by dsimp only [bin1, LayerBinData.etaB]; norm_num1⟩
    log_ladder := bin1_log_ladder
    ladder_dMin := ⟨by dsimp only [bin1, LayerBinData.dMin]; norm_num1,
      by dsimp only [bin1, LayerBinData.dMin]; norm_num1,
      by dsimp only [bin1, LayerBinData.dMin]; norm_num1⟩
    P0_le := hP.1
    P1_le := hP.2.1
    P2_le := hP.2.2.1
    P3_le := hP.2.2.2.1
    P4_le := hP.2.2.2.2
    transport_domain := ⟨by dsimp only [bin1, LayerBinData.b0m]; norm_num1,
      by dsimp only [bin1, LayerBinData.b0m]; norm_num1,
      by dsimp only [bin1, LayerBinData.c0m, LayerBinData.rLow]; norm_num1⟩
    log_transport := bin1_log_transport
    A0_bound := hE.1
    A2_bound := hE.2.1
    sqrt_bounds := ⟨hE.2.2.1, hE.2.2.2.1, hE.2.2.2.2⟩
    b0Lo_pos := hb0Lo
    walls_pos := walls_pos_of_basic bin1 hz.1 hz.2.1 (lt_trans
      (lt_trans zero_lt_one hgeom.2.2.1) hgeom.2.2.2.1)
      hgeom.2.2.1 (lt_trans (lt_trans zero_lt_one hgeom.2.2.1) hgeom.2.2.2.2.1)
      hpos.2.2.1 hpos.2.2.2.1 hpos.2.2.2.2.1 hpos.2.2.2.2.2.2.1 hpos.2.2.2.2.2.2.2.1
      hpLo (by dsimp only [bin1]; norm_num1) (by dsimp only [bin1]; norm_num1)
        (by dsimp only [bin1]; norm_num1) hb0Lo
  }

private lemma bin1_cI_and_cL :
    ((2993100393729773081165945971 : ℝ) / 62500000000000000000000000000) ≤ bin1.cILo ∧
    ((1851650525282007847 : ℝ) / 500000000000000) ≤ bin1.cLHi ∧
    bin1.cLHi ≤ ((1851650525282007860279678466162767 : ℝ) / 500000000000000000000000000000) ∧
    ((896121335205819397 : ℝ) / 1000000000000000) ≤ bin1.CXHi ∧
    bin1.CXHi ≤ ((448060667602909699 : ℝ) / 500000000000000) ∧
    ((369659437192213 : ℝ) / 1000000000000000) ≤ bin1.b0Lo := by
  have hcI : ((2993100393729773081165945971 : ℝ) / 62500000000000000000000000000) ≤ bin1.cILo :=
    cILo_ge_of_bounds bin1 ((23375279294444976687626711183 : ℝ) /
      500000000000000000000000000000) (by dsimp only [bin1]; norm_num1)
      (by dsimp only [bin1, LayerBinData.pLo, LayerBinData.k, LayerBinData.ul]; norm_num1)
      (by dsimp only [bin1]; norm_num1)
  have hCX_lo : ((896121335205819397 : ℝ) / 1000000000000000) ≤ bin1.CXHi := by
    dsimp only [bin1, LayerBinData.CXHi, LayerBinData.k, LayerBinData.ul]; norm_num1
  have hCX_hi30 : bin1.CXHi ≤ ((896121335205819397404257125179239 : ℝ) /
    1000000000000000000000000000000) := by
    dsimp only [bin1, LayerBinData.CXHi, LayerBinData.k, LayerBinData.ul]; norm_num1
  have hCX_hi15 : bin1.CXHi ≤ ((448060667602909699 : ℝ) /
    500000000000000) := le_trans hCX_hi30 (by norm_num1)
  have hxL_lo : ((4132588863888001 : ℝ) / 1000000000000000) ≤ bin1.xLHi := by
    dsimp only [bin1, LayerBinData.xLHi, LayerBinData.b0Lo, eps0Cert]; norm_num1
  have hxL_hi30 : bin1.xLHi ≤ ((165303554555520041083471581077 : ℝ) /
    40000000000000000000000000000) := by
    dsimp only [bin1, LayerBinData.xLHi, LayerBinData.b0Lo, eps0Cert]; norm_num1
  have hcL := cLHi_bounds_of_factors bin1 ((1851650525282007847 : ℝ) /
    500000000000000) ((1851650525282007860279678466162767 : ℝ) / 500000000000000000000000000000)
    (by norm_num1) hCX_lo hCX_hi30 (by norm_num1) hxL_lo hxL_hi30 (by norm_num1) (by norm_num1)
  have hb0 : ((369659437192213 : ℝ) / 1000000000000000) ≤ bin1.b0Lo := by
    dsimp only [bin1, LayerBinData.b0Lo, eps0Cert]; norm_num1
  exact ⟨hcI, hcL.1, hcL.2, hCX_lo, hCX_hi15, hb0⟩

private lemma bin1_Hv_and_HT :
    bin1.Hv ≤ ((38393821 : ℝ) / 3125) ∧
    bin1.HTHi ≤ ((4524614247 : ℝ) / 1000000) := by
  have hCL := bin1_cI_and_cL
  have hHv : bin1.Hv ≤ ((38393821 : ℝ) / 3125) :=
    Hv_le_of_bounds bin1 ((691372637770279 : ℝ) / 200000000000) ((992845338143159 : ℝ) /
    1000000000000) ((2274178533958253 : ℝ) / 1000000000000)
      (by dsimp only [bin1, LayerBinData.F0]; norm_num1)
      (by dsimp only [bin1, LayerBinData.CE, LayerBinData.k]; norm_num1)
      (by dsimp only [bin1, LayerBinData.Bv, LayerBinData.Tosc, sq1140Cert]; norm_num1)
      (by norm_num1)
  have hxT : bin1.xTHi ≤ ((750352241501743 : ℝ) / 200000000000000) :=
    xTHi_le_of_bounds bin1 ((369659437192213 : ℝ) / 1000000000000000) ((236052150412643 : ℝ) /
    500000000000000)
      (by dsimp only [bin1, LayerBinData.uh]; norm_num1) (by dsimp only [bin1]; norm_num1)
        (by dsimp only [bin1]; norm_num1)
      (by norm_num1) hCL.2.2.2.2.2 (by norm_num1)
      (by dsimp only [bin1, LayerBinData.CTsqHi, eps0Cert]; norm_num1)
      (by dsimp only [bin1, LayerBinData.uh]; norm_num1)
  have hHT : bin1.HTHi ≤ ((4524614247 : ℝ) / 1000000) :=
    HTHi_le_of_bounds bin1 ((38213301823 : ℝ) / 500000000000) ((290626139282357 : ℝ) / 250000000000)
      ((448060667602909699 : ℝ) / 500000000000000) ((750352241501743 : ℝ) / 200000000000000)
      (by dsimp only [bin1, LayerBinData.pHi, LayerBinData.k, LayerBinData.uh]; norm_num1)
      (by dsimp only [bin1, LayerBinData.BTHi, LayerBinData.k, sq32Cert]; norm_num1)
      (le_trans (by norm_num1) hCL.2.2.2.1) hCL.2.2.2.2.1
      (by norm_num1) hxT (by norm_num1)
  exact ⟨hHv, hHT⟩

theorem bin1_wall_and_delta_bounds :
    (47889606299 : ℝ) / 1000000000000 ≤ bin1.cILo ∧
    bin1.Hv ≤ (38393821 : ℝ) / 3125 ∧
    bin1.HTHi ≤ (4524614247 : ℝ) / 1000000 ∧
    bin1.cLHi ≤ (3703301051 : ℝ) / 1000000 ∧
    binDeltaLoNat 1 ≤ bin1.exactDelta ∧
    bin1.exactPhiV ≤ (63645099 : ℝ) / 1000000000000 ∧
    bin1.exactCT ≤ (11873551 : ℝ) / 500000000000 := by
  have hCL := bin1_cI_and_cL
  have hHT := bin1_Hv_and_HT
  have hcL_pos : 0 < bin1.cLHi := lt_of_lt_of_le (by norm_num1) hCL.2.1
  refine ⟨le_trans (by norm_num1) hCL.1, hHT.1, hHT.2, le_trans hCL.2.2.1 (by norm_num1), ?_, ?_,
    ?_⟩
  · exact exactDelta_ge_of_bounds bin1
      (by dsimp only [bin1]; norm_num1) (by dsimp only [bin1, LayerBinData.W0]; norm_num1)
      (by norm_num1) hCL.1 hcL_pos hCL.2.2.1
      (by simp only [bin1, binDeltaLoNat, LayerBinData.W0]; norm_num1)
  · exact exactPhiV_le_of_bounds bin1
      (by dsimp only [bin1]; norm_num1) (by dsimp only [bin1, LayerBinData.W2]; norm_num1)
      (by norm_num1) hHT.1 (by norm_num1) hCL.2.1
      (by dsimp only [bin1, LayerBinData.W2]; norm_num1)
  · exact exactCT_le_of_bounds bin1
      (by dsimp only [bin1]; norm_num1) (by dsimp only [bin1, LayerBinData.W0]; norm_num1)
      (by norm_num1) hHT.2 (by norm_num1) hCL.2.1
      (by dsimp only [bin1, LayerBinData.W0]; norm_num1)

/-- Layer-cake bin 2 on `[497/500, 199/200]` matching `lts/run.py` row 2. -/
noncomputable def bin2 : LayerBinData where
  zl := (497 : ℝ) / 500
  zh := (199 : ℝ) / 200
  wm := 1
  a := (99159 : ℝ) / 100000
  ell := (10921 : ℝ) / 10000
  t0 := (697 : ℝ) / 100000
  tauV := (79 : ℝ) / 12500
  tauT := (3 : ℝ) / 2000
  B := (2871 : ℝ) / 2500
  betaL := (441 : ℝ) / 1000
  rEta := (106 : ℝ) / 3125
  theta := (3159 : ℝ) / 10000
  gammaF := (643 : ℝ) / 1000
  D := (17529 : ℝ) / 12500
  cDip := (859 : ℝ) / 20000
  cStar := (109053 : ℝ) / 1000
  Lb0 := (2223693 : ℝ) / 1000000
  Lb1 := (423449 : ℝ) / 250000
  Lb2 := (82421 : ℝ) / 62500
  Lb3 := (60971 : ℝ) / 62500
  Lb4 := (632649 : ℝ) / 1000000
  pStarHi := (163419049367 : ℝ) / 100000000
  logC0 := (54459 : ℝ) / 125000
  j1 := (42171 : ℝ) / 25000
  j0 := (579101 : ℝ) / 500000
  sqA0k := (130222541 : ℝ) / 100000000
  sqA2k := (26706689 : ℝ) / 50000000
  sqJ1 := (22019119 : ℝ) / 20000000

private lemma bin2_log_ladder :
    Real.log (1 / (1 - bin2.etaB (1 - bin2.t0))) ≤ bin2.Lb0 ∧
    Real.log (1 / (1 - bin2.etaB (95 / 100))) ≤ bin2.Lb1 ∧
    Real.log (1 / (1 - bin2.etaB (90 / 100))) ≤ bin2.Lb2 ∧
    Real.log (1 / (1 - bin2.etaB (83 / 100))) ≤ bin2.Lb3 ∧
    Real.log (1 / (1 - bin2.etaB (72 / 100))) ≤ bin2.Lb4 :=
  ⟨log_le_of_expTaylor5_sq6 ((10353558693 : ℝ) / 10000000000) ((66997611 : ℝ) / 62500000)
  ((2872755123 : ℝ) / 2500000000) ((6602177597 : ℝ) / 5000000000) ((2179437451 : ℝ) / 1250000000)
  ((15199832329 : ℝ) / 5000000000)
      (by dsimp only [bin2, LayerBinData.etaB]; norm_num1) (by dsimp only [bin2]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin2, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin2, LayerBinData.etaB]; norm_num1),
   log_le_of_expTaylor5_sq6 ((5134094427 : ℝ) / 5000000000) ((5271785117 : ℝ) / 5000000000)
   ((11116687327 : ℝ) / 10000000000) ((772379607 : ℝ) / 625000000) ((15272198587 : ℝ) / 10000000000)
   ((2915500621 : ℝ) / 1250000000)
      (by dsimp only [bin2, LayerBinData.etaB]; norm_num1) (by dsimp only [bin2]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin2, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin2, LayerBinData.etaB]; norm_num1),
   log_le_of_expTaylor5_sq6 ((10208190037 : ℝ) / 10000000000) ((10420714383 : ℝ) / 10000000000)
   ((434365153 : ℝ) / 400000000) ((11792067883 : ℝ) / 10000000000) ((2781057299 : ℝ) / 2000000000)
   ((77342797 : ℝ) / 40000000)
      (by dsimp only [bin2, LayerBinData.etaB]; norm_num1) (by dsimp only [bin2]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin2, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin2, LayerBinData.etaB]; norm_num1),
   log_le_of_expTaylor5_sq6 ((2538398783 : ℝ) / 2500000000) ((1030954941 : ℝ) / 1000000000)
   ((10628680903 : ℝ) / 10000000000) ((11296885773 : ℝ) / 10000000000) ((199405669 : ℝ) / 156250000)
   ((16286769491 : ℝ) / 10000000000)
      (by dsimp only [bin2, LayerBinData.etaB]; norm_num1) (by dsimp only [bin2]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin2, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin2, LayerBinData.etaB]; norm_num1),
   log_le_of_expTaylor5_sq6 ((12624177 : ℝ) / 12500000) ((407986803 : ℝ) / 400000000) ((10403326963
   : ℝ) / 10000000000) ((10822921189 : ℝ) / 10000000000) ((5856781153 : ℝ) / 5000000000)
   ((13720754189 : ℝ) / 10000000000)
      (by dsimp only [bin2, LayerBinData.etaB]; norm_num1) (by dsimp only [bin2]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin2, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin2, LayerBinData.etaB]; norm_num1)⟩

private lemma bin2_ladder_P :
    (((3 / (4 * bin2.t0)) / 3) * ((6 / 5 : ℝ) / ((95 / 100 : ℝ) * bin2.rEta) +
      bin2.ladderC (1 - bin2.t0) bin2.Lb0) ≤ bin2.pStarHi) ∧
    (((3 / (4 * bin2.t0)) / 3) * ((6 / 5 : ℝ) / ((90 / 100 : ℝ) * bin2.rEta) +
      bin2.ladderC (95 / 100) bin2.Lb1) ≤ bin2.pStarHi) ∧
    (((3 * (bin2.dMin (90 / 100) - bin2.t0) / bin2.dMin (90 / 100) ^ 2) / 3) *
      ((6 / 5 : ℝ) / ((83 / 100 : ℝ) * bin2.rEta) + bin2.ladderC (90 / 100) bin2.Lb2) ≤
      bin2.pStarHi) ∧
    (((3 * (bin2.dMin (83 / 100) - bin2.t0) / bin2.dMin (83 / 100) ^ 2) / 3) *
      ((6 / 5 : ℝ) / ((72 / 100 : ℝ) * bin2.rEta) + bin2.ladderC (83 / 100) bin2.Lb3) ≤
      bin2.pStarHi) ∧
    (((3 * (bin2.dMin (72 / 100) - bin2.t0) / bin2.dMin (72 / 100) ^ 2) / 3) *
      ((6 / 5 : ℝ) / (bin2.mMin * bin2.rEta) + bin2.ladderC (72 / 100) bin2.Lb4) ≤
        bin2.pStarHi) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold LayerBinData.ladderC
    exact ladder_level_bound
      (by
        dsimp only [bin2]; norm_num1)
      (by
        dsimp only [bin2]; norm_num1)
      (by
        dsimp only [bin2, LayerBinData.etaB]; norm_num1)
  · unfold LayerBinData.ladderC
    exact ladder_level_bound
      (by
        dsimp only [bin2]; norm_num1)
      (by
        dsimp only [bin2]; norm_num1)
      (by
        dsimp only [bin2, LayerBinData.etaB]; norm_num1)
  · unfold LayerBinData.ladderC
    exact ladder_level_bound
      (by
        dsimp only [bin2, LayerBinData.dMin]; norm_num1)
      (by
        dsimp only [bin2, LayerBinData.dMin]; norm_num1)
      (by
        dsimp only [bin2, LayerBinData.dMin, LayerBinData.etaB]; norm_num1)
  · unfold LayerBinData.ladderC
    exact ladder_level_bound
      (by
        dsimp only [bin2, LayerBinData.dMin]; norm_num1)
      (by
        dsimp only [bin2, LayerBinData.dMin]; norm_num1)
      (by
        dsimp only [bin2, LayerBinData.dMin, LayerBinData.etaB]; norm_num1)
  · unfold LayerBinData.ladderC
    exact ladder_level_bound
      (by
        dsimp only [bin2, LayerBinData.dMin]; norm_num1)
      (by
        dsimp only [bin2, LayerBinData.dMin, LayerBinData.mMin]; norm_num1)
      (by
        dsimp only [bin2, LayerBinData.dMin, LayerBinData.mMin, LayerBinData.etaB]; norm_num1)

private lemma bin2_log_transport :
    Real.log bin2.c0m ≤ bin2.logC0 ∧
    Real.log (bin2.c0m / bin2.b0m) ≤ bin2.j1 ∧
    Real.log (1 + 2 * bin2.ell) ≤ bin2.j0 :=
  ⟨log_le_of_expTaylor5_sq6 ((5034152989 : ℝ) / 5000000000) ((5068539263 : ℝ) / 5000000000)
  ((1284504513 : ℝ) / 1250000000) ((10559691801 : ℝ) / 10000000000) ((11150709093 : ℝ) /
  10000000000) ((12433831327 : ℝ) / 10000000000)
      (by dsimp only [bin2, LayerBinData.c0m, LayerBinData.rLow]; norm_num1)
        (by dsimp only [bin2]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin2, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin2, LayerBinData.c0m, LayerBinData.rLow]; norm_num1),
   log_le_of_expTaylor5_sq6 ((10267072891 : ℝ) / 10000000000) ((5270639287 : ℝ) / 5000000000)
   ((11111855397 : ℝ) / 10000000000) ((3086833259 : ℝ) / 2500000000) ((1524566331 : ℝ) / 1000000000)
   ((1452689061 : ℝ) / 625000000)
      (by dsimp only [bin2, LayerBinData.c0m, LayerBinData.rLow,
        LayerBinData.b0m]; norm_num1) (by dsimp only [bin2]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin2, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin2, LayerBinData.c0m, LayerBinData.rLow, LayerBinData.b0m]; norm_num1),
   log_le_of_expTaylor5_sq6 ((407304659 : ℝ) / 400000000) ((10368567827 : ℝ) / 10000000000)
   ((5375359939 : ℝ) / 5000000000) ((11557797789 : ℝ) / 10000000000) ((13358268973 : ℝ) /
   10000000000) ((3568866999 : ℝ) / 2000000000)
      (by dsimp only [bin2]; norm_num1) (by dsimp only [bin2]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin2, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin2]; norm_num1)⟩

private lemma bin2_envelopes_and_sqrts :
    A0New bin2.D bin2.b0m bin2.c0m ≤ bin2.A0Hi ∧
    A2New bin2.D bin2.b2m ≤ bin2.A2Hi ∧
    Real.sqrt (bin2.A0Hi / bin2.k) ≤ bin2.sqA0k ∧
    Real.sqrt (bin2.A2Hi / bin2.k) ≤ bin2.sqA2k ∧
    Real.sqrt ((1 + 3 * bin2.j1) / 5) ≤ bin2.sqJ1 := by
  have hD_pos : 0 < bin2.D := by dsimp only [bin2]; norm_num1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold LayerBinData.A0Hi
    exact A0New_le_rational_bound hD_pos
      (by dsimp only [bin2, LayerBinData.b0m]; norm_num1)
      (by dsimp only [bin2, LayerBinData.b0m]; norm_num1)
      (by dsimp only [bin2, LayerBinData.c0m, LayerBinData.rLow]; norm_num1)
      s3LoCert_pos s3LoCert_le_sqrt3 M0Const_le_M0HiCert bin2_log_transport.1
  · unfold LayerBinData.A2Hi
    exact A2New_le_rational_bound hD_pos
      (by dsimp only [bin2, LayerBinData.b2m]; norm_num1)
      (by dsimp only [bin2, LayerBinData.b2m]; norm_num1)
      s3LoCert_pos s3LoCert_le_sqrt3
  · rw [A0Hi_div_k_eq bin2 hD_pos.ne']
    exact sqrt_le_of_le_sq (by dsimp only [bin2]; norm_num1)
      (by dsimp only [bin2, LayerBinData.b0m, s3LoCert, M0HiCert]; norm_num1)
  · rw [A2Hi_div_k_eq bin2 hD_pos.ne']
    exact sqrt_le_of_le_sq (by dsimp only [bin2]; norm_num1)
      (by dsimp only [bin2, LayerBinData.b2m, s3LoCert]; norm_num1)
  · exact sqrt_le_of_le_sq (by dsimp only [bin2]; norm_num1) (by dsimp only [bin2]; norm_num1)

theorem bin2_valid : BinCertificateValid bin2 := by
  have hz : 0 < bin2.zl ∧ bin2.zl < bin2.zh ∧ bin2.zh ≤ 1 :=
    ⟨by dsimp only [bin2]; norm_num1,
    by dsimp only [bin2]; norm_num1,
    by dsimp only [bin2]; norm_num1⟩
  have hgeom : 0 < bin2.a ∧ bin2.a < 1 ∧ 1 < bin2.ell ∧ bin2.ell < bin2.D ∧ bin2.ell < bin2.B ∧
    bin2.D ^ 2 ≤ 2 * bin2.a ^ 2 :=
    ⟨by dsimp only [bin2]; norm_num1,
      by dsimp only [bin2]; norm_num1,
      by dsimp only [bin2]; norm_num1,
      by dsimp only [bin2]; norm_num1,
      by dsimp only [bin2]; norm_num1,
      by dsimp only [bin2]; norm_num1⟩
  have hpos : 0 < bin2.t0 ∧ bin2.t0 < (1 : ℝ) / 3 ∧ 0 < bin2.tauV ∧ 0 < bin2.tauT ∧ 0 < bin2.betaL ∧
      0 < bin2.rEta ∧ 0 < bin2.theta ∧ bin2.theta < 1 ∧ 0 < bin2.gammaF :=
    ⟨by dsimp only [bin2]; norm_num1,
      by dsimp only [bin2]; norm_num1,
      by dsimp only [bin2]; norm_num1,
      by dsimp only [bin2]; norm_num1,
      by dsimp only [bin2]; norm_num1,
      by dsimp only [bin2]; norm_num1,
      by dsimp only [bin2]; norm_num1,
      by dsimp only [bin2]; norm_num1,
      by dsimp only [bin2]; norm_num1⟩
  have hpLo : 0 < bin2.pLo := by
    dsimp only [bin2, LayerBinData.pLo, LayerBinData.k, LayerBinData.ul]; norm_num1
  have hb0Lo : 0 < bin2.b0Lo := by dsimp only [bin2, LayerBinData.b0Lo, eps0Cert]; norm_num1
  have hP := bin2_ladder_P
  have hE := bin2_envelopes_and_sqrts
  exact {
    z_range := hz
    w_range := ⟨by dsimp only [bin2]; norm_num1, by dsimp only [bin2]; norm_num1⟩
    geom := hgeom
    pos_params := hpos
    pLo_pos := hpLo
    dip_valid := ⟨by dsimp only [bin2]; norm_num1,
      by dsimp only [bin2]; norm_num1,
      by dsimp only [bin2]; norm_num1,
      by dsimp only [bin2, LayerBinData.etaV]; norm_num1⟩
    rLow_pos := by dsimp only [bin2, LayerBinData.rLow]; norm_num1
    ladder_cuts := ⟨by dsimp only [bin2, LayerBinData.mMin]; norm_num1,
      by norm_num1,
      by norm_num1,
      by norm_num1,
      by dsimp only [bin2]; norm_num1⟩
    eta_lt_one := ⟨by dsimp only [bin2, LayerBinData.etaB]; norm_num1,
      by dsimp only [bin2, LayerBinData.etaB]; norm_num1,
      by dsimp only [bin2, LayerBinData.etaB]; norm_num1,
      by dsimp only [bin2, LayerBinData.etaB]; norm_num1,
      by dsimp only [bin2, LayerBinData.etaB]; norm_num1⟩
    log_ladder := bin2_log_ladder
    ladder_dMin := ⟨by dsimp only [bin2, LayerBinData.dMin]; norm_num1,
      by dsimp only [bin2, LayerBinData.dMin]; norm_num1,
      by dsimp only [bin2, LayerBinData.dMin]; norm_num1⟩
    P0_le := hP.1
    P1_le := hP.2.1
    P2_le := hP.2.2.1
    P3_le := hP.2.2.2.1
    P4_le := hP.2.2.2.2
    transport_domain := ⟨by dsimp only [bin2, LayerBinData.b0m]; norm_num1,
      by dsimp only [bin2, LayerBinData.b0m]; norm_num1,
      by dsimp only [bin2, LayerBinData.c0m, LayerBinData.rLow]; norm_num1⟩
    log_transport := bin2_log_transport
    A0_bound := hE.1
    A2_bound := hE.2.1
    sqrt_bounds := ⟨hE.2.2.1, hE.2.2.2.1, hE.2.2.2.2⟩
    b0Lo_pos := hb0Lo
    walls_pos := walls_pos_of_basic bin2 hz.1 hz.2.1 (lt_trans
      (lt_trans zero_lt_one hgeom.2.2.1) hgeom.2.2.2.1)
      hgeom.2.2.1 (lt_trans (lt_trans zero_lt_one hgeom.2.2.1) hgeom.2.2.2.2.1)
      hpos.2.2.1 hpos.2.2.2.1 hpos.2.2.2.2.1 hpos.2.2.2.2.2.2.1 hpos.2.2.2.2.2.2.2.1
      hpLo (by dsimp only [bin2]; norm_num1) (by dsimp only [bin2]; norm_num1)
        (by dsimp only [bin2]; norm_num1) hb0Lo
  }

private lemma bin2_cI_and_cL :
    ((12291421767533623142874697187 : ℝ) / 250000000000000000000000000000) ≤ bin2.cILo ∧
    ((3336299761142657293 : ℝ) / 1000000000000000) ≤ bin2.cLHi ∧
    bin2.cLHi ≤ ((417037470142832192912393543699401 : ℝ) / 125000000000000000000000000000) ∧
    ((84544058384924829 : ℝ) / 100000000000000) ≤ bin2.CXHi ∧
    bin2.CXHi ≤ ((845440583849248291 : ℝ) / 1000000000000000) ∧
    ((92605854913227 : ℝ) / 250000000000000) ≤ bin2.b0Lo := by
  have hcI : ((12291421767533623142874697187 : ℝ) / 250000000000000000000000000000) ≤ bin2.cILo :=
    cILo_ge_of_bounds bin2 ((481897236296773422455423099 : ℝ) /
      10000000000000000000000000000) (by dsimp only [bin2]; norm_num1)
      (by dsimp only [bin2, LayerBinData.pLo, LayerBinData.k, LayerBinData.ul]; norm_num1)
      (by dsimp only [bin2]; norm_num1)
  have hCX_lo : ((84544058384924829 : ℝ) / 100000000000000) ≤ bin2.CXHi := by
    dsimp only [bin2, LayerBinData.CXHi, LayerBinData.k, LayerBinData.ul]; norm_num1
  have hCX_hi30 : bin2.CXHi ≤ ((211360145962312072701247765529049 : ℝ) /
    250000000000000000000000000000) := by
    dsimp only [bin2, LayerBinData.CXHi, LayerBinData.k, LayerBinData.ul]; norm_num1
  have hCX_hi15 : bin2.CXHi ≤ ((845440583849248291 : ℝ) /
    1000000000000000) := le_trans hCX_hi30 (by norm_num1)
  have hxL_lo : ((3946226174703671 : ℝ) / 1000000000000000) ≤ bin2.xLHi := by
    dsimp only [bin2, LayerBinData.xLHi, LayerBinData.b0Lo, eps0Cert]; norm_num1
  have hxL_hi30 : bin2.xLHi ≤ ((1973113087351835645972377841521 : ℝ) /
    500000000000000000000000000000) := by
    dsimp only [bin2, LayerBinData.xLHi, LayerBinData.b0Lo, eps0Cert]; norm_num1
  have hcL := cLHi_bounds_of_factors bin2 ((3336299761142657293 : ℝ) /
    1000000000000000) ((417037470142832192912393543699401 : ℝ) / 125000000000000000000000000000)
    (by norm_num1) hCX_lo hCX_hi30 (by norm_num1) hxL_lo hxL_hi30 (by norm_num1) (by norm_num1)
  have hb0 : ((92605854913227 : ℝ) / 250000000000000) ≤ bin2.b0Lo := by
    dsimp only [bin2, LayerBinData.b0Lo, eps0Cert]; norm_num1
  exact ⟨hcI, hcL.1, hcL.2, hCX_lo, hCX_hi15, hb0⟩

private lemma bin2_Hv_and_HT :
    bin2.Hv ≤ ((1511935297 : ℝ) / 125000) ∧
    bin2.HTHi ≤ ((67259254 : ℝ) / 15625) := by
  have hCL := bin2_cI_and_cL
  have hHv : bin2.Hv ≤ ((1511935297 : ℝ) / 125000) :=
    Hv_le_of_bounds bin2 ((3403180071889593 : ℝ) / 1000000000000) ((188860760927713 : ℝ) /
    200000000000) ((2313643652903411 : ℝ) / 1000000000000)
      (by dsimp only [bin2, LayerBinData.F0]; norm_num1)
      (by dsimp only [bin2, LayerBinData.CE, LayerBinData.k]; norm_num1)
      (by dsimp only [bin2, LayerBinData.Bv, LayerBinData.Tosc, sq1140Cert]; norm_num1)
      (by norm_num1)
  have hxT : bin2.xTHi ≤ ((3924535533791859 : ℝ) / 1000000000000000) :=
    xTHi_le_of_bounds bin2 ((92605854913227 : ℝ) / 250000000000000) ((59068387804899 : ℝ) /
    125000000000000)
      (by dsimp only [bin2, LayerBinData.uh]; norm_num1) (by dsimp only [bin2]; norm_num1)
        (by dsimp only [bin2]; norm_num1)
      (by norm_num1) hCL.2.2.2.2.2 (by norm_num1)
      (by dsimp only [bin2, LayerBinData.CTsqHi, eps0Cert]; norm_num1)
      (by dsimp only [bin2, LayerBinData.uh]; norm_num1)
  have hHT : bin2.HTHi ≤ ((67259254 : ℝ) / 15625) :=
    HTHi_le_of_bounds bin2 ((39158953357 : ℝ) / 500000000000) ((246638081178651 : ℝ) / 250000000000)
      ((845440583849248291 : ℝ) / 1000000000000000) ((3924535533791859 : ℝ) / 1000000000000000)
      (by dsimp only [bin2, LayerBinData.pHi, LayerBinData.k, LayerBinData.uh]; norm_num1)
      (by dsimp only [bin2, LayerBinData.BTHi, LayerBinData.k, sq32Cert]; norm_num1)
      (le_trans (by norm_num1) hCL.2.2.2.1) hCL.2.2.2.2.1
      (by norm_num1) hxT (by norm_num1)
  exact ⟨hHv, hHT⟩

theorem bin2_wall_and_delta_bounds :
    (4916568707 : ℝ) / 100000000000 ≤ bin2.cILo ∧
    bin2.Hv ≤ (1511935297 : ℝ) / 125000 ∧
    bin2.HTHi ≤ (67259254 : ℝ) / 15625 ∧
    bin2.cLHi ≤ (1668149881 : ℝ) / 500000 ∧
    binDeltaLoNat 2 ≤ bin2.exactDelta ∧
    bin2.exactPhiV ≤ (11799653 : ℝ) / 200000000000 ∧
    bin2.exactCT ≤ (21230081 : ℝ) / 1000000000000 := by
  have hCL := bin2_cI_and_cL
  have hHT := bin2_Hv_and_HT
  have hcL_pos : 0 < bin2.cLHi := lt_of_lt_of_le (by norm_num1) hCL.2.1
  refine ⟨le_trans (by norm_num1) hCL.1, hHT.1, hHT.2, le_trans hCL.2.2.1 (by norm_num1), ?_, ?_,
    ?_⟩
  · exact exactDelta_ge_of_bounds bin2
      (by dsimp only [bin2]; norm_num1) (by dsimp only [bin2, LayerBinData.W0]; norm_num1)
      (by norm_num1) hCL.1 hcL_pos hCL.2.2.1
      (by simp only [bin2, binDeltaLoNat, LayerBinData.W0]; norm_num1)
  · exact exactPhiV_le_of_bounds bin2
      (by dsimp only [bin2]; norm_num1) (by dsimp only [bin2, LayerBinData.W2]; norm_num1)
      (by norm_num1) hHT.1 (by norm_num1) hCL.2.1
      (by dsimp only [bin2, LayerBinData.W2]; norm_num1)
  · exact exactCT_le_of_bounds bin2
      (by dsimp only [bin2]; norm_num1) (by dsimp only [bin2, LayerBinData.W0]; norm_num1)
      (by norm_num1) hHT.2 (by norm_num1) hCL.2.1
      (by dsimp only [bin2, LayerBinData.W0]; norm_num1)

end LiebOxford

end

end Papers.lieb_oxford_screening
