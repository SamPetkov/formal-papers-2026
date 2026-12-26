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

public import Papers.lieb_oxford_screening.ExactBinCerts0to2
public import Papers.lieb_oxford_screening.ExactBinCerts3to5
public import Papers.lieb_oxford_screening.ExactBinCerts6to8

/-!
# Exact Layer-Cake Bin Certificates (Bin 9 and Assembly)
-/

namespace Papers.lieb_oxford_screening

@[expose] public section

open Real MeasureTheory
open scoped BigOperators

namespace LiebOxford

/-- Layer-cake bin 9 on `[1999/2000, 1]` matching `lts/run.py` row 9. -/
noncomputable def bin9 : LayerBinData where
  zl := (1999 : ℝ) / 2000
  zh := 1
  wm := 1
  a := (1239 : ℝ) / 1250
  ell := (10947 : ℝ) / 10000
  t0 := (73 : ℝ) / 10000
  tauV := (677 : ℝ) / 100000
  tauT := (39 : ℝ) / 20000
  B := (1441 : ℝ) / 1250
  betaL := (339 : ℝ) / 1000
  rEta := (3487 : ℝ) / 100000
  theta := (2167 : ℝ) / 10000
  gammaF := (681 : ℝ) / 1000
  D := (175221 : ℝ) / 125000
  cDip := (138 : ℝ) / 3125
  cStar := (25899 : ℝ) / 250
  Lb0 := (43897 : ℝ) / 20000
  Lb1 := (1681053 : ℝ) / 1000000
  Lb2 := (1310857 : ℝ) / 1000000
  Lb3 := (485387 : ℝ) / 500000
  Lb4 := (78763 : ℝ) / 125000
  pStarHi := (473751323 : ℝ) / 312500
  logC0 := (216337 : ℝ) / 500000
  j1 := (421107 : ℝ) / 250000
  j0 := (1159833 : ℝ) / 1000000
  sqA0k := (130062301 : ℝ) / 100000000
  sqA2k := (53392341 : ℝ) / 100000000
  sqJ1 := (110029851 : ℝ) / 100000000

private lemma bin9_log_ladder :
    Real.log (1 / (1 - bin9.etaB (1 - bin9.t0))) ≤ bin9.Lb0 ∧
    Real.log (1 / (1 - bin9.etaB (95 / 100))) ≤ bin9.Lb1 ∧
    Real.log (1 / (1 - bin9.etaB (90 / 100))) ≤ bin9.Lb2 ∧
    Real.log (1 / (1 - bin9.etaB (83 / 100))) ≤ bin9.Lb3 ∧
    Real.log (1 / (1 - bin9.etaB (72 / 100))) ≤ bin9.Lb4 :=
  ⟨log_le_of_expTaylor5_sq6 ((10348893687 : ℝ) / 10000000000) ((5354980027 : ℝ) / 5000000000)
  ((2294064887 : ℝ) / 2000000000) ((1644604283 : ℝ) / 1250000000) ((3462045757 : ℝ) / 2000000000)
  ((14982201029 : ℝ) / 5000000000)
      (by dsimp only [bin9, LayerBinData.etaB]; norm_num1) (by dsimp only [bin9]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin9, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin9, LayerBinData.etaB]; norm_num1),
   log_le_of_expTaylor5_sq6 ((2053228913 : ℝ) / 2000000000) ((5269686211 : ℝ) / 5000000000)
   ((694239819 : ℝ) / 625000000) ((385575141 : ℝ) / 312500000) ((1522362259 : ℝ) / 1000000000)
   ((5793967119 : ℝ) / 2500000000)
      (by dsimp only [bin9, LayerBinData.etaB]; norm_num1) (by dsimp only [bin9]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin9, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin9, LayerBinData.etaB]; norm_num1),
   log_le_of_expTaylor5_sq6 ((10206933391 : ℝ) / 10000000000) ((2604537231 : ℝ) / 2500000000)
   ((108537827 : ℝ) / 100000000) ((11780459889 : ℝ) / 10000000000) ((13877923519 : ℝ) / 10000000000)
   ((19259676119 : ℝ) / 10000000000)
      (by dsimp only [bin9, LayerBinData.etaB]; norm_num1) (by dsimp only [bin9]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin9, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin9, LayerBinData.etaB]; norm_num1),
   log_le_of_expTaylor5_sq6 ((10152839669 : ℝ) / 10000000000) ((5154007667 : ℝ) / 5000000000)
   ((2656379503 : ℝ) / 2500000000) ((5645081651 : ℝ) / 5000000000) ((6373389369 : ℝ) / 5000000000)
   ((16248036819 : ℝ) / 10000000000)
      (by dsimp only [bin9, LayerBinData.etaB]; norm_num1) (by dsimp only [bin9]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin9, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin9, LayerBinData.etaB]; norm_num1),
   log_le_of_expTaylor5_sq6 ((10098940001 : ℝ) / 10000000000) ((5099429457 : ℝ) / 5000000000)
   ((5200836157 : ℝ) / 5000000000) ((2704869673 : ℝ) / 2500000000) ((2926527979 : ℝ) / 2500000000)
   ((6851652809 : ℝ) / 5000000000)
      (by dsimp only [bin9, LayerBinData.etaB]; norm_num1) (by dsimp only [bin9]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin9, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin9, LayerBinData.etaB]; norm_num1)⟩

private lemma bin9_ladder_P :
    (((3 / (4 * bin9.t0)) / 3) * ((6 / 5 : ℝ) / ((95 / 100 : ℝ) * bin9.rEta) +
      bin9.ladderC (1 - bin9.t0) bin9.Lb0) ≤ bin9.pStarHi) ∧
    (((3 / (4 * bin9.t0)) / 3) * ((6 / 5 : ℝ) / ((90 / 100 : ℝ) * bin9.rEta) +
      bin9.ladderC (95 / 100) bin9.Lb1) ≤ bin9.pStarHi) ∧
    (((3 * (bin9.dMin (90 / 100) - bin9.t0) / bin9.dMin (90 / 100) ^ 2) / 3) *
      ((6 / 5 : ℝ) / ((83 / 100 : ℝ) * bin9.rEta) + bin9.ladderC (90 / 100) bin9.Lb2) ≤
      bin9.pStarHi) ∧
    (((3 * (bin9.dMin (83 / 100) - bin9.t0) / bin9.dMin (83 / 100) ^ 2) / 3) *
      ((6 / 5 : ℝ) / ((72 / 100 : ℝ) * bin9.rEta) + bin9.ladderC (83 / 100) bin9.Lb3) ≤
      bin9.pStarHi) ∧
    (((3 * (bin9.dMin (72 / 100) - bin9.t0) / bin9.dMin (72 / 100) ^ 2) / 3) *
      ((6 / 5 : ℝ) / (bin9.mMin * bin9.rEta) + bin9.ladderC (72 / 100) bin9.Lb4) ≤
        bin9.pStarHi) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold LayerBinData.ladderC
    exact ladder_level_bound
      (by
        dsimp only [bin9]; norm_num1)
      (by
        dsimp only [bin9]; norm_num1)
      (by
        dsimp only [bin9, LayerBinData.etaB]; norm_num1)
  · unfold LayerBinData.ladderC
    exact ladder_level_bound
      (by
        dsimp only [bin9]; norm_num1)
      (by
        dsimp only [bin9]; norm_num1)
      (by
        dsimp only [bin9, LayerBinData.etaB]; norm_num1)
  · unfold LayerBinData.ladderC
    exact ladder_level_bound
      (by
        dsimp only [bin9, LayerBinData.dMin]; norm_num1)
      (by
        dsimp only [bin9, LayerBinData.dMin]; norm_num1)
      (by
        dsimp only [bin9, LayerBinData.dMin, LayerBinData.etaB]; norm_num1)
  · unfold LayerBinData.ladderC
    exact ladder_level_bound
      (by
        dsimp only [bin9, LayerBinData.dMin]; norm_num1)
      (by
        dsimp only [bin9, LayerBinData.dMin]; norm_num1)
      (by
        dsimp only [bin9, LayerBinData.dMin, LayerBinData.etaB]; norm_num1)
  · unfold LayerBinData.ladderC
    exact ladder_level_bound
      (by
        dsimp only [bin9, LayerBinData.dMin]; norm_num1)
      (by
        dsimp only [bin9, LayerBinData.dMin, LayerBinData.mMin]; norm_num1)
      (by
        dsimp only [bin9, LayerBinData.dMin, LayerBinData.mMin, LayerBinData.etaB]; norm_num1)

private lemma bin9_log_transport :
    Real.log bin9.c0m ≤ bin9.logC0 ∧
    Real.log (bin9.c0m / bin9.b0m) ≤ bin9.j1 ∧
    Real.log (1 + 2 * bin9.ell) ≤ bin9.j0 :=
  ⟨log_le_of_expTaylor5_sq6 ((629239647 : ℝ) / 625000000) ((10136128853 : ℝ) / 10000000000)
  ((2568527703 : ℝ) / 2500000000) ((10555735297 : ℝ) / 10000000000) ((5571177383 : ℝ) / 5000000000)
  ((12415206973 : ℝ) / 10000000000)
      (by dsimp only [bin9, LayerBinData.c0m, LayerBinData.rLow]; norm_num1)
        (by dsimp only [bin9]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin9, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin9, LayerBinData.c0m, LayerBinData.rLow]; norm_num1),
   log_le_of_expTaylor5_sq6 ((5133342979 : ℝ) / 5000000000) ((1317560507 : ℝ) / 1250000000)
   ((11110180413 : ℝ) / 10000000000) ((4821723 : ℝ) / 3906250) ((3047294591 : ℝ) / 2000000000)
   ((2321501081 : ℝ) / 1000000000)
      (by dsimp only [bin9, LayerBinData.c0m, LayerBinData.rLow,
        LayerBinData.b0m]; norm_num1) (by dsimp only [bin9]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin9, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin9, LayerBinData.c0m, LayerBinData.rLow, LayerBinData.b0m]; norm_num1),
   log_le_of_expTaylor5_sq6 ((1272859497 : ℝ) / 1250000000) ((5184548157 : ℝ) / 5000000000)
   ((2687953959 : ℝ) / 2500000000) ((11560154377 : ℝ) / 10000000000) ((6681858461 : ℝ) / 5000000000)
   ((17858892997 : ℝ) / 10000000000)
      (by dsimp only [bin9]; norm_num1) (by dsimp only [bin9]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin9, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin9]; norm_num1)⟩

private lemma bin9_envelopes_and_sqrts :
    A0New bin9.D bin9.b0m bin9.c0m ≤ bin9.A0Hi ∧
    A2New bin9.D bin9.b2m ≤ bin9.A2Hi ∧
    Real.sqrt (bin9.A0Hi / bin9.k) ≤ bin9.sqA0k ∧
    Real.sqrt (bin9.A2Hi / bin9.k) ≤ bin9.sqA2k ∧
    Real.sqrt ((1 + 3 * bin9.j1) / 5) ≤ bin9.sqJ1 := by
  have hD_pos : 0 < bin9.D := by dsimp only [bin9]; norm_num1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold LayerBinData.A0Hi
    exact A0New_le_rational_bound hD_pos
      (by dsimp only [bin9, LayerBinData.b0m]; norm_num1)
      (by dsimp only [bin9, LayerBinData.b0m]; norm_num1)
      (by dsimp only [bin9, LayerBinData.c0m, LayerBinData.rLow]; norm_num1)
      s3LoCert_pos s3LoCert_le_sqrt3 M0Const_le_M0HiCert bin9_log_transport.1
  · unfold LayerBinData.A2Hi
    exact A2New_le_rational_bound hD_pos
      (by dsimp only [bin9, LayerBinData.b2m]; norm_num1)
      (by dsimp only [bin9, LayerBinData.b2m]; norm_num1)
      s3LoCert_pos s3LoCert_le_sqrt3
  · rw [A0Hi_div_k_eq bin9 hD_pos.ne']
    exact sqrt_le_of_le_sq (by dsimp only [bin9]; norm_num1)
      (by dsimp only [bin9, LayerBinData.b0m, s3LoCert, M0HiCert]; norm_num1)
  · rw [A2Hi_div_k_eq bin9 hD_pos.ne']
    exact sqrt_le_of_le_sq (by dsimp only [bin9]; norm_num1)
      (by dsimp only [bin9, LayerBinData.b2m, s3LoCert]; norm_num1)
  · exact sqrt_le_of_le_sq (by dsimp only [bin9]; norm_num1) (by dsimp only [bin9]; norm_num1)

theorem bin9_valid : BinCertificateValid bin9 := by
  have hz : 0 < bin9.zl ∧ bin9.zl < bin9.zh ∧ bin9.zh ≤ 1 :=
    ⟨by dsimp only [bin9]; norm_num1,
    by dsimp only [bin9]; norm_num1,
    by dsimp only [bin9]; norm_num1⟩
  have hgeom : 0 < bin9.a ∧ bin9.a < 1 ∧ 1 < bin9.ell ∧ bin9.ell < bin9.D ∧ bin9.ell < bin9.B ∧
    bin9.D ^ 2 ≤ 2 * bin9.a ^ 2 :=
    ⟨by dsimp only [bin9]; norm_num1,
      by dsimp only [bin9]; norm_num1,
      by dsimp only [bin9]; norm_num1,
      by dsimp only [bin9]; norm_num1,
      by dsimp only [bin9]; norm_num1,
      by dsimp only [bin9]; norm_num1⟩
  have hpos : 0 < bin9.t0 ∧ bin9.t0 < (1 : ℝ) / 3 ∧ 0 < bin9.tauV ∧ 0 < bin9.tauT ∧ 0 < bin9.betaL ∧
      0 < bin9.rEta ∧ 0 < bin9.theta ∧ bin9.theta < 1 ∧ 0 < bin9.gammaF :=
    ⟨by dsimp only [bin9]; norm_num1,
      by dsimp only [bin9]; norm_num1,
      by dsimp only [bin9]; norm_num1,
      by dsimp only [bin9]; norm_num1,
      by dsimp only [bin9]; norm_num1,
      by dsimp only [bin9]; norm_num1,
      by dsimp only [bin9]; norm_num1,
      by dsimp only [bin9]; norm_num1,
      by dsimp only [bin9]; norm_num1⟩
  have hpLo : 0 < bin9.pLo := by
    dsimp only [bin9, LayerBinData.pLo, LayerBinData.k, LayerBinData.ul]; norm_num1
  have hb0Lo : 0 < bin9.b0Lo := by dsimp only [bin9, LayerBinData.b0Lo, eps0Cert]; norm_num1
  have hP := bin9_ladder_P
  have hE := bin9_envelopes_and_sqrts
  exact {
    z_range := hz
    w_range := ⟨by dsimp only [bin9]; norm_num1, by dsimp only [bin9]; norm_num1⟩
    geom := hgeom
    pos_params := hpos
    pLo_pos := hpLo
    dip_valid := ⟨by dsimp only [bin9]; norm_num1,
      by dsimp only [bin9]; norm_num1,
      by dsimp only [bin9]; norm_num1,
      by dsimp only [bin9, LayerBinData.etaV]; norm_num1⟩
    rLow_pos := by dsimp only [bin9, LayerBinData.rLow]; norm_num1
    ladder_cuts := ⟨by dsimp only [bin9, LayerBinData.mMin]; norm_num1,
      by norm_num1,
      by norm_num1,
      by norm_num1,
      by dsimp only [bin9]; norm_num1⟩
    eta_lt_one := ⟨by dsimp only [bin9, LayerBinData.etaB]; norm_num1,
      by dsimp only [bin9, LayerBinData.etaB]; norm_num1,
      by dsimp only [bin9, LayerBinData.etaB]; norm_num1,
      by dsimp only [bin9, LayerBinData.etaB]; norm_num1,
      by dsimp only [bin9, LayerBinData.etaB]; norm_num1⟩
    log_ladder := bin9_log_ladder
    ladder_dMin := ⟨by dsimp only [bin9, LayerBinData.dMin]; norm_num1,
      by dsimp only [bin9, LayerBinData.dMin]; norm_num1,
      by dsimp only [bin9, LayerBinData.dMin]; norm_num1⟩
    P0_le := hP.1
    P1_le := hP.2.1
    P2_le := hP.2.2.1
    P3_le := hP.2.2.2.1
    P4_le := hP.2.2.2.2
    transport_domain := ⟨by dsimp only [bin9, LayerBinData.b0m]; norm_num1,
      by dsimp only [bin9, LayerBinData.b0m]; norm_num1,
      by dsimp only [bin9, LayerBinData.c0m, LayerBinData.rLow]; norm_num1⟩
    log_transport := bin9_log_transport
    A0_bound := hE.1
    A2_bound := hE.2.1
    sqrt_bounds := ⟨hE.2.2.1, hE.2.2.2.1, hE.2.2.2.2⟩
    b0Lo_pos := hb0Lo
    walls_pos := walls_pos_of_basic bin9 hz.1 hz.2.1 (lt_trans
      (lt_trans zero_lt_one hgeom.2.2.1) hgeom.2.2.2.1)
      hgeom.2.2.1 (lt_trans (lt_trans zero_lt_one hgeom.2.2.1) hgeom.2.2.2.2.1)
      hpos.2.2.1 hpos.2.2.2.1 hpos.2.2.2.2.1 hpos.2.2.2.2.2.2.1 hpos.2.2.2.2.2.2.2.1
      hpLo (by dsimp only [bin9]; norm_num1) (by dsimp only [bin9]; norm_num1)
        (by dsimp only [bin9]; norm_num1) hb0Lo
  }

private lemma bin9_cI_and_cL :
    ((30190726875912198341165832237 : ℝ) / 500000000000000000000000000000) ≤ bin9.cILo ∧
    ((1262671650252724221 : ℝ) / 500000000000000) ≤ bin9.cLHi ∧
    bin9.cLHi ≤ ((1262671650252724291492861130532121 : ℝ) / 500000000000000000000000000000) ∧
    ((185242894976774527 : ℝ) / 250000000000000) ≤ bin9.CXHi ∧
    bin9.CXHi ≤ ((740971579907098109 : ℝ) / 1000000000000000) ∧
    ((46823407105033 : ℝ) / 125000000000000) ≤ bin9.b0Lo := by
  have hcI : ((30190726875912198341165832237 : ℝ) / 500000000000000000000000000000) ≤ bin9.cILo :=
    cILo_ge_of_bounds bin9 ((30190726875912198341165832237 : ℝ) /
      500000000000000000000000000000) (by dsimp only [bin9]; norm_num1)
      (by dsimp only [bin9, LayerBinData.pLo, LayerBinData.k, LayerBinData.ul]; norm_num1)
      (by dsimp only [bin9]; norm_num1)
  have hCX_lo : ((185242894976774527 : ℝ) / 250000000000000) ≤ bin9.CXHi := by
    dsimp only [bin9, LayerBinData.CXHi, LayerBinData.k, LayerBinData.ul]; norm_num1
  have hCX_hi30 : bin9.CXHi ≤ ((740971579907098108110414935702189 : ℝ) /
    1000000000000000000000000000000) := by
    dsimp only [bin9, LayerBinData.CXHi, LayerBinData.k, LayerBinData.ul]; norm_num1
  have hCX_hi15 : bin9.CXHi ≤ ((740971579907098109 : ℝ) /
    1000000000000000) := le_trans hCX_hi30 (by norm_num1)
  have hxL_lo : ((3408151363675881 : ℝ) / 1000000000000000) ≤ bin9.xLHi := by
    dsimp only [bin9, LayerBinData.xLHi, LayerBinData.b0Lo, eps0Cert]; norm_num1
  have hxL_hi30 : bin9.xLHi ≤ ((136326054547035247560630105927 : ℝ) /
    40000000000000000000000000000) := by
    dsimp only [bin9, LayerBinData.xLHi, LayerBinData.b0Lo, eps0Cert]; norm_num1
  have hcL := cLHi_bounds_of_factors bin9 ((1262671650252724221 : ℝ) /
    500000000000000) ((1262671650252724291492861130532121 : ℝ) / 500000000000000000000000000000)
    (by norm_num1) hCX_lo hCX_hi30 (by norm_num1) hxL_lo hxL_hi30 (by norm_num1) (by norm_num1)
  have hb0 : ((46823407105033 : ℝ) / 125000000000000) ≤ bin9.b0Lo := by
    dsimp only [bin9, LayerBinData.b0Lo, eps0Cert]; norm_num1
  exact ⟨hcI, hcL.1, hcL.2, hCX_lo, hCX_hi15, hb0⟩

private lemma bin9_Hv_and_HT :
    bin9.Hv ≤ ((11842373797 : ℝ) / 1000000) ∧
    bin9.HTHi ≤ ((1108548889 : ℝ) / 250000) := by
  have hCL := bin9_cI_and_cL
  have hHv : bin9.Hv ≤ ((11842373797 : ℝ) / 1000000) :=
    Hv_le_of_bounds bin9 ((638697198691557 : ℝ) / 200000000000) ((1098849217361173 : ℝ) /
    1000000000000) ((2184619572040699 : ℝ) / 1000000000000)
      (by dsimp only [bin9, LayerBinData.F0]; norm_num1)
      (by dsimp only [bin9, LayerBinData.CE, LayerBinData.k]; norm_num1)
      (by dsimp only [bin9, LayerBinData.Bv, LayerBinData.Tosc, sq1140Cert]; norm_num1)
      (by norm_num1)
  have hxT : bin9.xTHi ≤ ((4982762058079489 : ℝ) / 1000000000000000) :=
    xTHi_le_of_bounds bin9 ((46823407105033 : ℝ) / 125000000000000) ((23735215555759 : ℝ) /
    50000000000000)
      (by dsimp only [bin9, LayerBinData.uh]; norm_num1) (by dsimp only [bin9]; norm_num1)
        (by dsimp only [bin9]; norm_num1)
      (by norm_num1) hCL.2.2.2.2.2 (by norm_num1)
      (by dsimp only [bin9, LayerBinData.CTsqHi, eps0Cert]; norm_num1)
      (by dsimp only [bin9, LayerBinData.uh]; norm_num1)
  have hHT : bin9.HTHi ≤ ((1108548889 : ℝ) / 250000) :=
    HTHi_le_of_bounds bin9 ((92801869487 : ℝ) / 1000000000000) ((23188052462029 : ℝ) / 31250000000)
      ((740971579907098109 : ℝ) / 1000000000000000) ((4982762058079489 : ℝ) / 1000000000000000)
      (by dsimp only [bin9, LayerBinData.pHi, LayerBinData.k, LayerBinData.uh]; norm_num1)
      (by dsimp only [bin9, LayerBinData.BTHi, LayerBinData.k, sq32Cert]; norm_num1)
      (le_trans (by norm_num1) hCL.2.2.2.1) hCL.2.2.2.2.1
      (by norm_num1) hxT (by norm_num1)
  exact ⟨hHv, hHT⟩

theorem bin9_wall_and_delta_bounds :
    (60381453751 : ℝ) / 1000000000000 ≤ bin9.cILo ∧
    bin9.Hv ≤ (11842373797 : ℝ) / 1000000 ∧
    bin9.HTHi ≤ (1108548889 : ℝ) / 250000 ∧
    bin9.cLHi ≤ (2525343301 : ℝ) / 1000000 ∧
    binDeltaLoNat 9 ≤ bin9.exactDelta ∧
    bin9.exactPhiV ≤ (351413 : ℝ) / 200000000000 ∧
    bin9.exactCT ≤ (131669 : ℝ) / 200000000000 := by
  have hCL := bin9_cI_and_cL
  have hHT := bin9_Hv_and_HT
  have hcL_pos : 0 < bin9.cLHi := lt_of_lt_of_le (by norm_num1) hCL.2.1
  refine ⟨le_trans (by norm_num1) hCL.1, hHT.1, hHT.2, le_trans hCL.2.2.1 (by norm_num1), ?_, ?_,
    ?_⟩
  · exact exactDelta_ge_of_bounds bin9
      (by dsimp only [bin9]; norm_num1) (by dsimp only [bin9, LayerBinData.W0]; norm_num1)
      (by norm_num1) hCL.1 hcL_pos hCL.2.2.1
      (by simp only [bin9, binDeltaLoNat, LayerBinData.W0]; norm_num1)
  · exact exactPhiV_le_of_bounds bin9
      (by dsimp only [bin9]; norm_num1) (by dsimp only [bin9, LayerBinData.W2]; norm_num1)
      (by norm_num1) hHT.1 (by norm_num1) hCL.2.1
      (by dsimp only [bin9, LayerBinData.W2]; norm_num1)
  · exact exactCT_le_of_bounds bin9
      (by dsimp only [bin9]; norm_num1) (by dsimp only [bin9, LayerBinData.W0]; norm_num1)
      (by norm_num1) hHT.2 (by norm_num1) hCL.2.1
      (by dsimp only [bin9, LayerBinData.W0]; norm_num1)

/-- Indexed family of all 10 certified layer-cake bins on `[0.9920, 1.0000]`. -/
noncomputable def layerBin : ℕ → LayerBinData
  | 0 => bin0
  | 1 => bin1
  | 2 => bin2
  | 3 => bin3
  | 4 => bin4
  | 5 => bin5
  | 6 => bin6
  | 7 => bin7
  | 8 => bin8
  | 9 => bin9
  | _ => bin9

/-- All 10 layer-cake bins satisfy every step of `BinCertificateValid` inside the Lean kernel. -/
theorem all_bins_valid : ∀ m ∈ Finset.range 10, BinCertificateValid (layerBin m) := by
  intro m hm
  rw [Finset.mem_range] at hm
  match m, hm with
  | 0, _ => exact bin0_valid
  | 1, _ => exact bin1_valid
  | 2, _ => exact bin2_valid
  | 3, _ => exact bin3_valid
  | 4, _ => exact bin4_valid
  | 5, _ => exact bin5_valid
  | 6, _ => exact bin6_valid
  | 7, _ => exact bin7_valid
  | 8, _ => exact bin8_valid
  | 9, _ => exact bin9_valid
  | _ + 10, h => omega

/-- Every bin's exact formula `exactDelta` bounds the 36-decimal floor `binDeltaLoNat m` from above.
-/
theorem all_bins_delta_ge : ∀ m ∈ Finset.range 10, binDeltaLoNat m ≤ (layerBin m).exactDelta := by
  intro m hm
  rw [Finset.mem_range] at hm
  match m, hm with
  | 0, _ => exact bin0_wall_and_delta_bounds.2.2.2.2.1
  | 1, _ => exact bin1_wall_and_delta_bounds.2.2.2.2.1
  | 2, _ => exact bin2_wall_and_delta_bounds.2.2.2.2.1
  | 3, _ => exact bin3_wall_and_delta_bounds.2.2.2.2.1
  | 4, _ => exact bin4_wall_and_delta_bounds.2.2.2.2.1
  | 5, _ => exact bin5_wall_and_delta_bounds.2.2.2.2.1
  | 6, _ => exact bin6_wall_and_delta_bounds.2.2.2.2.1
  | 7, _ => exact bin7_wall_and_delta_bounds.2.2.2.2.1
  | 8, _ => exact bin8_wall_and_delta_bounds.2.2.2.2.1
  | 9, _ => exact bin9_wall_and_delta_bounds.2.2.2.2.1
  | _ + 10, h => omega

/-- Total exact 10-bin decrement lower-bounds `deltaCertLo = 1.420402887517566086026632065e-9`. -/
theorem deltaCertLo_le_sum_exactDelta :
    deltaCertLo ≤ ∑ m ∈ Finset.range 10, (layerBin m).exactDelta :=
  Finset.sum_le_sum all_bins_delta_ge

/-! ### 5. End-to-End Kernel Assembly From Raw Bin Packing to `1.450792756325144650505193072407` -/

/-- **Layer-Cake Assembly From Raw 10-Bin Packing Inequalities:**
Given the per-bin packing inequalities using the kernel-verified wall constants `cILo`, `Hv`,
`HTHi`, `cLHi`, the Tonelli bound `∑ w_m L_m ≤ L`, and the coupled 1D ODE reserve for the exact
bin couplings `exactPhiV`, `exactCT`, proves `(∑_m (layerBin m).exactDelta) * I ≤ J - (3/8) Var +
L`. -/
theorem exact_layer_cake_case2_closure
    (Vm Lbin : ℕ → ℝ) (I T J Var L : ℝ)
    (hpack : ∀ m ∈ Finset.range 10,
      (layerBin m).cILo * (layerBin m).W0 * I ≤
        (layerBin m).Hv * (layerBin m).W2 * Vm m +
        (layerBin m).HTHi * (layerBin m).W0 * T +
        (layerBin m).cLHi * Lbin m)
    (htonelli : ∑ m ∈ Finset.range 10, (layerBin m).wm * Lbin m ≤ L)
    (hode : (∑ m ∈ Finset.range 10, (layerBin m).exactPhiV * Vm m) +
      (∑ m ∈ Finset.range 10, (layerBin m).exactCT) * T ≤ J - (3 / 8 : ℝ) * Var) :
    (∑ m ∈ Finset.range 10, (layerBin m).exactDelta) * I ≤ (J - (3 / 8 : ℝ) * Var) + L := by
  refine layer_cake_finite_assembly 10
    (fun m => (layerBin m).exactDelta)
    (fun m => (layerBin m).exactPhiV)
    (fun m => (layerBin m).exactCT)
    Vm (fun m => (layerBin m).wm * Lbin m) I T J Var L ?_ htonelli hode
  intro m hm
  have hv := all_bins_valid m hm
  exact bin_packing_assembly hv.w_range.1 hv.walls_pos.2.2.2 (hpack m hm)

/-- **End-to-End Kernel-Verified Upper Closure (`C_LO ≤ 1.450792756325144650505193072407`):**
Combines our kernel-verified Machin `π` bracket (`real_pi_lt_piHiCert`), all 10 kernel-verified
layer-cake bins (`all_bins_delta_ge`), the Case 1 reserve (`δ_case1 = 1/15000000`), and the
35-digit cube inequality (`certified_cube_ineq`) to deduce `C_LO ≤ upperCert` directly from
Pálsson's physical closure `C_LO ≤ (9/10 - δ) (4 Real.pi / 3)^(1/3)` with NO external `π` bound. -/
theorem exact_certified_upper_closure {C_LO δ : ℝ}
    (hδ_le : δ ≤ (9 : ℝ) / 10)
    (hδ_ge : min ((4 / 3 : ℝ) * eps0Cert * ((1 : ℝ) / 2000))
      (∑ m ∈ Finset.range 10, (layerBin m).exactDelta) ≤ δ)
    (hpalsson : C_LO ≤ ((9 : ℝ) / 10 - δ) * ((4 * Real.pi / 3) ^ ((1 : ℝ) / 3))) :
    C_LO ≤ upperCert := by
  unfold eps0Cert at hδ_ge
  exact certified_upper_endpoint_closure hδ_le all_bins_delta_ge hδ_ge
    Real.pi_pos (le_of_lt real_pi_lt_piHiCert) hpalsson

end LiebOxford

end

end Papers.lieb_oxford_screening
