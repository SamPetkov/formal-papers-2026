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
# Exact Layer-Cake Bin Certificates (Bins 6 to 8)
-/

namespace Papers.lieb_oxford_screening

@[expose] public section

open Real MeasureTheory
open scoped BigOperators

namespace LiebOxford

/-- Layer-cake bin 6 on `[499/500, 1997/2000]` matching `lts/run.py` row 6. -/
noncomputable def bin6 : LayerBinData where
  zl := (499 : ℝ) / 500
  zh := (1997 : ℝ) / 2000
  wm := 1
  a := (99129 : ℝ) / 100000
  ell := (2737 : ℝ) / 2500
  t0 := (363 : ℝ) / 50000
  tauV := (649 : ℝ) / 100000
  tauT := (173 : ℝ) / 100000
  B := (5753 : ℝ) / 5000
  betaL := (91 : ℝ) / 250
  rEta := (687 : ℝ) / 20000
  theta := (2571 : ℝ) / 10000
  gammaF := (84 : ℝ) / 125
  D := (280379 : ℝ) / 200000
  cDip := (87 : ℝ) / 2000
  cStar := (25871 : ℝ) / 250
  Lb0 := (557011 : ℝ) / 250000
  Lb1 := (1698743 : ℝ) / 1000000
  Lb2 := (165223 : ℝ) / 125000
  Lb3 := (488687 : ℝ) / 500000
  Lb4 := (633631 : ℝ) / 1000000
  pStarHi := (155405741571 : ℝ) / 100000000
  logC0 := (431699 : ℝ) / 1000000
  j1 := (1683517 : ℝ) / 1000000
  j0 := (144987 : ℝ) / 125000
  sqA0k := (13001007 : ℝ) / 10000000
  sqA2k := (53397181 : ℝ) / 100000000
  sqJ1 := (110005009 : ℝ) / 100000000

private lemma bin6_log_ladder :
    Real.log (1 / (1 - bin6.etaB (1 - bin6.t0))) ≤ bin6.Lb0 ∧
    Real.log (1 / (1 - bin6.etaB (95 / 100))) ≤ bin6.Lb1 ∧
    Real.log (1 / (1 - bin6.etaB (90 / 100))) ≤ bin6.Lb2 ∧
    Real.log (1 / (1 - bin6.etaB (83 / 100))) ≤ bin6.Lb3 ∧
    Real.log (1 / (1 - bin6.etaB (72 / 100))) ≤ bin6.Lb4 :=
  ⟨log_le_of_expTaylor5_sq6 ((10354262597 : ℝ) / 10000000000) ((167516803 : ℝ) / 156250000)
  ((2873536439 : ℝ) / 2500000000) ((6605769333 : ℝ) / 5000000000) ((136363089 : ℝ) / 78125000)
  ((380823389 : ℝ) / 125000000)
      (by dsimp only [bin6, LayerBinData.etaB]; norm_num1) (by dsimp only [bin6]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin6, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin6, LayerBinData.etaB]; norm_num1),
   log_le_of_expTaylor5_sq6 ((1283622823 : ℝ) / 1250000000) ((10545200331 : ℝ) / 10000000000)
   ((5560062501 : ℝ) / 5000000000) ((6182859003 : ℝ) / 5000000000) ((764554909 : ℝ) / 500000000)
   ((4676353671 : ℝ) / 2000000000)
      (by dsimp only [bin6, LayerBinData.etaB]; norm_num1) (by dsimp only [bin6]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin6, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin6, LayerBinData.etaB]; norm_num1),
   log_le_of_expTaylor5_sq6 ((5104338107 : ℝ) / 5000000000) ((2605426751 : ℝ) / 2500000000)
   ((10861197687 : ℝ) / 10000000000) ((11796561519 : ℝ) / 10000000000) ((13915886367 : ℝ) /
   10000000000) ((19365189337 : ℝ) / 10000000000)
      (by dsimp only [bin6, LayerBinData.etaB]; norm_num1) (by dsimp only [bin6]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin6, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin6, LayerBinData.etaB]; norm_num1),
   log_le_of_expTaylor5_sq6 ((5076943367 : ℝ) / 5000000000) ((515507079 : ℝ) / 500000000)
   ((10629901939 : ℝ) / 10000000000) ((11299481523 : ℝ) / 10000000000) ((3191957067 : ℝ) /
   2500000000) ((4075435967 : ℝ) / 2500000000)
      (by dsimp only [bin6, LayerBinData.etaB]; norm_num1) (by dsimp only [bin6]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin6, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin6, LayerBinData.etaB]; norm_num1),
   log_le_of_expTaylor5_sq6 ((10099496563 : ℝ) / 10000000000) ((5099991541 : ℝ) / 5000000000)
   ((10403965487 : ℝ) / 10000000000) ((2164849957 : ℝ) / 2000000000) ((585821917 : ℝ) / 500000000)
   ((13727492737 : ℝ) / 10000000000)
      (by dsimp only [bin6, LayerBinData.etaB]; norm_num1) (by dsimp only [bin6]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin6, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin6, LayerBinData.etaB]; norm_num1)⟩

private lemma bin6_ladder_P :
    (((3 / (4 * bin6.t0)) / 3) * ((6 / 5 : ℝ) / ((95 / 100 : ℝ) * bin6.rEta) +
      bin6.ladderC (1 - bin6.t0) bin6.Lb0) ≤ bin6.pStarHi) ∧
    (((3 / (4 * bin6.t0)) / 3) * ((6 / 5 : ℝ) / ((90 / 100 : ℝ) * bin6.rEta) +
      bin6.ladderC (95 / 100) bin6.Lb1) ≤ bin6.pStarHi) ∧
    (((3 * (bin6.dMin (90 / 100) - bin6.t0) / bin6.dMin (90 / 100) ^ 2) / 3) *
      ((6 / 5 : ℝ) / ((83 / 100 : ℝ) * bin6.rEta) + bin6.ladderC (90 / 100) bin6.Lb2) ≤
      bin6.pStarHi) ∧
    (((3 * (bin6.dMin (83 / 100) - bin6.t0) / bin6.dMin (83 / 100) ^ 2) / 3) *
      ((6 / 5 : ℝ) / ((72 / 100 : ℝ) * bin6.rEta) + bin6.ladderC (83 / 100) bin6.Lb3) ≤
      bin6.pStarHi) ∧
    (((3 * (bin6.dMin (72 / 100) - bin6.t0) / bin6.dMin (72 / 100) ^ 2) / 3) *
      ((6 / 5 : ℝ) / (bin6.mMin * bin6.rEta) + bin6.ladderC (72 / 100) bin6.Lb4) ≤
        bin6.pStarHi) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold LayerBinData.ladderC
    exact ladder_level_bound
      (by
        dsimp only [bin6]; norm_num1)
      (by
        dsimp only [bin6]; norm_num1)
      (by
        dsimp only [bin6, LayerBinData.etaB]; norm_num1)
  · unfold LayerBinData.ladderC
    exact ladder_level_bound
      (by
        dsimp only [bin6]; norm_num1)
      (by
        dsimp only [bin6]; norm_num1)
      (by
        dsimp only [bin6, LayerBinData.etaB]; norm_num1)
  · unfold LayerBinData.ladderC
    exact ladder_level_bound
      (by
        dsimp only [bin6, LayerBinData.dMin]; norm_num1)
      (by
        dsimp only [bin6, LayerBinData.dMin]; norm_num1)
      (by
        dsimp only [bin6, LayerBinData.dMin, LayerBinData.etaB]; norm_num1)
  · unfold LayerBinData.ladderC
    exact ladder_level_bound
      (by
        dsimp only [bin6, LayerBinData.dMin]; norm_num1)
      (by
        dsimp only [bin6, LayerBinData.dMin]; norm_num1)
      (by
        dsimp only [bin6, LayerBinData.dMin, LayerBinData.etaB]; norm_num1)
  · unfold LayerBinData.ladderC
    exact ladder_level_bound
      (by
        dsimp only [bin6, LayerBinData.dMin]; norm_num1)
      (by
        dsimp only [bin6, LayerBinData.dMin, LayerBinData.mMin]; norm_num1)
      (by
        dsimp only [bin6, LayerBinData.dMin, LayerBinData.mMin, LayerBinData.etaB]; norm_num1)

private lemma bin6_log_transport :
    Real.log bin6.c0m ≤ bin6.logC0 ∧
    Real.log (bin6.c0m / bin6.b0m) ≤ bin6.j1 ∧
    Real.log (1 + 2 * bin6.ell) ≤ bin6.j0 :=
  ⟨log_le_of_expTaylor5_sq6 ((629230061 : ℝ) / 625000000) ((10135820023 : ℝ) / 10000000000)
  ((10273484753 : ℝ) / 10000000000) ((10554448897 : ℝ) / 10000000000) ((11139639151 : ℝ) /
  10000000000) ((12409156041 : ℝ) / 10000000000)
      (by dsimp only [bin6, LayerBinData.c0m, LayerBinData.rLow]; norm_num1)
        (by dsimp only [bin6]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin6, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin6, LayerBinData.c0m, LayerBinData.rLow]; norm_num1),
   log_le_of_expTaylor5_sq6 ((10266539819 : ℝ) / 10000000000) ((2108036797 : ℝ) / 2000000000)
   ((11109547843 : ℝ) / 10000000000) ((12342205327 : ℝ) / 10000000000) ((15233003233 : ℝ) /
   10000000000) ((23204438749 : ℝ) / 10000000000)
      (by dsimp only [bin6, LayerBinData.c0m, LayerBinData.rLow,
        LayerBinData.b0m]; norm_num1) (by dsimp only [bin6]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin6, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin6, LayerBinData.c0m, LayerBinData.rLow, LayerBinData.b0m]; norm_num1),
   log_le_of_expTaylor5_sq6 ((10182885999 : ℝ) / 10000000000) ((5184558363 : ℝ) / 5000000000)
   ((10751858167 : ℝ) / 10000000000) ((2890061351 : ℝ) / 2500000000) ((668196369 : ℝ) / 500000000)
   ((17859455501 : ℝ) / 10000000000)
      (by dsimp only [bin6]; norm_num1) (by dsimp only [bin6]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin6, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin6]; norm_num1)⟩

private lemma bin6_envelopes_and_sqrts :
    A0New bin6.D bin6.b0m bin6.c0m ≤ bin6.A0Hi ∧
    A2New bin6.D bin6.b2m ≤ bin6.A2Hi ∧
    Real.sqrt (bin6.A0Hi / bin6.k) ≤ bin6.sqA0k ∧
    Real.sqrt (bin6.A2Hi / bin6.k) ≤ bin6.sqA2k ∧
    Real.sqrt ((1 + 3 * bin6.j1) / 5) ≤ bin6.sqJ1 := by
  have hD_pos : 0 < bin6.D := by dsimp only [bin6]; norm_num1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold LayerBinData.A0Hi
    exact A0New_le_rational_bound hD_pos
      (by dsimp only [bin6, LayerBinData.b0m]; norm_num1)
      (by dsimp only [bin6, LayerBinData.b0m]; norm_num1)
      (by dsimp only [bin6, LayerBinData.c0m, LayerBinData.rLow]; norm_num1)
      s3LoCert_pos s3LoCert_le_sqrt3 M0Const_le_M0HiCert bin6_log_transport.1
  · unfold LayerBinData.A2Hi
    exact A2New_le_rational_bound hD_pos
      (by dsimp only [bin6, LayerBinData.b2m]; norm_num1)
      (by dsimp only [bin6, LayerBinData.b2m]; norm_num1)
      s3LoCert_pos s3LoCert_le_sqrt3
  · rw [A0Hi_div_k_eq bin6 hD_pos.ne']
    exact sqrt_le_of_le_sq (by dsimp only [bin6]; norm_num1)
      (by dsimp only [bin6, LayerBinData.b0m, s3LoCert, M0HiCert]; norm_num1)
  · rw [A2Hi_div_k_eq bin6 hD_pos.ne']
    exact sqrt_le_of_le_sq (by dsimp only [bin6]; norm_num1)
      (by dsimp only [bin6, LayerBinData.b2m, s3LoCert]; norm_num1)
  · exact sqrt_le_of_le_sq (by dsimp only [bin6]; norm_num1) (by dsimp only [bin6]; norm_num1)

theorem bin6_valid : BinCertificateValid bin6 := by
  have hz : 0 < bin6.zl ∧ bin6.zl < bin6.zh ∧ bin6.zh ≤ 1 :=
    ⟨by dsimp only [bin6]; norm_num1,
    by dsimp only [bin6]; norm_num1,
    by dsimp only [bin6]; norm_num1⟩
  have hgeom : 0 < bin6.a ∧ bin6.a < 1 ∧ 1 < bin6.ell ∧ bin6.ell < bin6.D ∧ bin6.ell < bin6.B ∧
    bin6.D ^ 2 ≤ 2 * bin6.a ^ 2 :=
    ⟨by dsimp only [bin6]; norm_num1,
      by dsimp only [bin6]; norm_num1,
      by dsimp only [bin6]; norm_num1,
      by dsimp only [bin6]; norm_num1,
      by dsimp only [bin6]; norm_num1,
      by dsimp only [bin6]; norm_num1⟩
  have hpos : 0 < bin6.t0 ∧ bin6.t0 < (1 : ℝ) / 3 ∧ 0 < bin6.tauV ∧ 0 < bin6.tauT ∧ 0 < bin6.betaL ∧
      0 < bin6.rEta ∧ 0 < bin6.theta ∧ bin6.theta < 1 ∧ 0 < bin6.gammaF :=
    ⟨by dsimp only [bin6]; norm_num1,
      by dsimp only [bin6]; norm_num1,
      by dsimp only [bin6]; norm_num1,
      by dsimp only [bin6]; norm_num1,
      by dsimp only [bin6]; norm_num1,
      by dsimp only [bin6]; norm_num1,
      by dsimp only [bin6]; norm_num1,
      by dsimp only [bin6]; norm_num1,
      by dsimp only [bin6]; norm_num1⟩
  have hpLo : 0 < bin6.pLo := by
    dsimp only [bin6, LayerBinData.pLo, LayerBinData.k, LayerBinData.ul]; norm_num1
  have hb0Lo : 0 < bin6.b0Lo := by dsimp only [bin6, LayerBinData.b0Lo, eps0Cert]; norm_num1
  have hP := bin6_ladder_P
  have hE := bin6_envelopes_and_sqrts
  exact {
    z_range := hz
    w_range := ⟨by dsimp only [bin6]; norm_num1, by dsimp only [bin6]; norm_num1⟩
    geom := hgeom
    pos_params := hpos
    pLo_pos := hpLo
    dip_valid := ⟨by dsimp only [bin6]; norm_num1,
      by dsimp only [bin6]; norm_num1,
      by dsimp only [bin6]; norm_num1,
      by dsimp only [bin6, LayerBinData.etaV]; norm_num1⟩
    rLow_pos := by dsimp only [bin6, LayerBinData.rLow]; norm_num1
    ladder_cuts := ⟨by dsimp only [bin6, LayerBinData.mMin]; norm_num1,
      by norm_num1,
      by norm_num1,
      by norm_num1,
      by dsimp only [bin6]; norm_num1⟩
    eta_lt_one := ⟨by dsimp only [bin6, LayerBinData.etaB]; norm_num1,
      by dsimp only [bin6, LayerBinData.etaB]; norm_num1,
      by dsimp only [bin6, LayerBinData.etaB]; norm_num1,
      by dsimp only [bin6, LayerBinData.etaB]; norm_num1,
      by dsimp only [bin6, LayerBinData.etaB]; norm_num1⟩
    log_ladder := bin6_log_ladder
    ladder_dMin := ⟨by dsimp only [bin6, LayerBinData.dMin]; norm_num1,
      by dsimp only [bin6, LayerBinData.dMin]; norm_num1,
      by dsimp only [bin6, LayerBinData.dMin]; norm_num1⟩
    P0_le := hP.1
    P1_le := hP.2.1
    P2_le := hP.2.2.1
    P3_le := hP.2.2.2.1
    P4_le := hP.2.2.2.2
    transport_domain := ⟨by dsimp only [bin6, LayerBinData.b0m]; norm_num1,
      by dsimp only [bin6, LayerBinData.b0m]; norm_num1,
      by dsimp only [bin6, LayerBinData.c0m, LayerBinData.rLow]; norm_num1⟩
    log_transport := bin6_log_transport
    A0_bound := hE.1
    A2_bound := hE.2.1
    sqrt_bounds := ⟨hE.2.2.1, hE.2.2.2.1, hE.2.2.2.2⟩
    b0Lo_pos := hb0Lo
    walls_pos := walls_pos_of_basic bin6 hz.1 hz.2.1 (lt_trans
      (lt_trans zero_lt_one hgeom.2.2.1) hgeom.2.2.2.1)
      hgeom.2.2.1 (lt_trans (lt_trans zero_lt_one hgeom.2.2.1) hgeom.2.2.2.2.1)
      hpos.2.2.1 hpos.2.2.2.1 hpos.2.2.2.2.1 hpos.2.2.2.2.2.2.1 hpos.2.2.2.2.2.2.2.1
      hpLo (by dsimp only [bin6]; norm_num1) (by dsimp only [bin6]; norm_num1)
        (by dsimp only [bin6]; norm_num1) hb0Lo
  }

private lemma bin6_cI_and_cL :
    ((11497778738797716388690994063 : ℝ) / 200000000000000000000000000000) ≤ bin6.cILo ∧
    ((2730041780614667927 : ℝ) / 1000000000000000) ≤ bin6.cLHi ∧
    bin6.cLHi ≤ ((2730041780614668060729740738935791 : ℝ) / 1000000000000000000000000000000) ∧
    ((18935712206599931 : ℝ) / 25000000000000) ≤ bin6.CXHi ∧
    bin6.CXHi ≤ ((757428488263997241 : ℝ) / 1000000000000000) ∧
    ((373458186368479 : ℝ) / 1000000000000000) ≤ bin6.b0Lo := by
  have hcI : ((11497778738797716388690994063 : ℝ) / 200000000000000000000000000000) ≤ bin6.cILo :=
    cILo_ge_of_bounds bin6 ((11428947131216098390626087619 : ℝ) /
      200000000000000000000000000000) (by dsimp only [bin6]; norm_num1)
      (by dsimp only [bin6, LayerBinData.pLo, LayerBinData.k, LayerBinData.ul]; norm_num1)
      (by dsimp only [bin6]; norm_num1)
  have hCX_lo : ((18935712206599931 : ℝ) / 25000000000000) ≤ bin6.CXHi := by
    dsimp only [bin6, LayerBinData.CXHi, LayerBinData.k, LayerBinData.ul]; norm_num1
  have hCX_hi30 : bin6.CXHi ≤ ((757428488263997240972571321279967 : ℝ) /
    1000000000000000000000000000000) := by
    dsimp only [bin6, LayerBinData.CXHi, LayerBinData.k, LayerBinData.ul]; norm_num1
  have hCX_hi15 : bin6.CXHi ≤ ((757428488263997241 : ℝ) /
    1000000000000000) := le_trans hCX_hi30 (by norm_num1)
  have hxL_lo : ((1802177910466399 : ℝ) / 500000000000000) ≤ bin6.xLHi := by
    dsimp only [bin6, LayerBinData.xLHi, LayerBinData.b0Lo, eps0Cert]; norm_num1
  have hxL_hi30 : bin6.xLHi ≤ ((3604355820932798171330538458833 : ℝ) /
    1000000000000000000000000000000) := by
    dsimp only [bin6, LayerBinData.xLHi, LayerBinData.b0Lo, eps0Cert]; norm_num1
  have hcL := cLHi_bounds_of_factors bin6 ((2730041780614667927 : ℝ) /
    1000000000000000) ((2730041780614668060729740738935791 : ℝ) / 1000000000000000000000000000000)
    (by norm_num1) hCX_lo hCX_hi30 (by norm_num1) hxL_lo hxL_hi30 (by norm_num1) (by norm_num1)
  have hb0 : ((373458186368479 : ℝ) / 1000000000000000) ≤ bin6.b0Lo := by
    dsimp only [bin6, LayerBinData.b0Lo, eps0Cert]; norm_num1
  exact ⟨hcI, hcL.1, hcL.2, hCX_lo, hCX_hi15, hb0⟩

private lemma bin6_Hv_and_HT :
    bin6.Hv ≤ ((5968532781 : ℝ) / 500000) ∧
    bin6.HTHi ≤ ((131113751 : ℝ) / 31250) := by
  have hCL := bin6_cI_and_cL
  have hHv : bin6.Hv ≤ ((5968532781 : ℝ) / 500000) :=
    Hv_le_of_bounds bin6 ((813734774968167 : ℝ) / 250000000000) ((260389921897331 : ℝ) /
    250000000000) ((567485822491569 : ℝ) / 250000000000)
      (by dsimp only [bin6, LayerBinData.F0]; norm_num1)
      (by dsimp only [bin6, LayerBinData.CE, LayerBinData.k]; norm_num1)
      (by dsimp only [bin6, LayerBinData.Bv, LayerBinData.Tosc, sq1140Cert]; norm_num1)
      (by norm_num1)
  have hxT : bin6.xTHi ≤ ((4429019897003589 : ℝ) / 1000000000000000) :=
    xTHi_le_of_bounds bin6 ((373458186368479 : ℝ) / 1000000000000000) ((474067101167479 : ℝ) /
    1000000000000000)
      (by dsimp only [bin6, LayerBinData.uh]; norm_num1) (by dsimp only [bin6]; norm_num1)
        (by dsimp only [bin6]; norm_num1)
      (by norm_num1) hCL.2.2.2.2.2 (by norm_num1)
      (by dsimp only [bin6, LayerBinData.CTsqHi, eps0Cert]; norm_num1)
      (by dsimp only [bin6, LayerBinData.uh]; norm_num1)
  have hHT : bin6.HTHi ≤ ((131113751 : ℝ) / 31250) :=
    HTHi_le_of_bounds bin6 ((1769575863 : ℝ) / 20000000000) ((840885707997697 : ℝ) / 1000000000000)
      ((757428488263997241 : ℝ) / 1000000000000000) ((4429019897003589 : ℝ) / 1000000000000000)
      (by dsimp only [bin6, LayerBinData.pHi, LayerBinData.k, LayerBinData.uh]; norm_num1)
      (by dsimp only [bin6, LayerBinData.BTHi, LayerBinData.k, sq32Cert]; norm_num1)
      (le_trans (by norm_num1) hCL.2.2.2.1) hCL.2.2.2.2.1
      (by norm_num1) hxT (by norm_num1)
  exact ⟨hHv, hHT⟩

theorem bin6_wall_and_delta_bounds :
    (57488893693 : ℝ) / 1000000000000 ≤ bin6.cILo ∧
    bin6.Hv ≤ (5968532781 : ℝ) / 500000 ∧
    bin6.HTHi ≤ (131113751 : ℝ) / 31250 ∧
    bin6.cLHi ≤ (2730041781 : ℝ) / 1000000 ∧
    binDeltaLoNat 6 ≤ bin6.exactDelta ∧
    bin6.exactPhiV ≤ (11427287 : ℝ) / 1000000000000 ∧
    bin6.exactCT ≤ (2015327 : ℝ) / 500000000000 := by
  have hCL := bin6_cI_and_cL
  have hHT := bin6_Hv_and_HT
  have hcL_pos : 0 < bin6.cLHi := lt_of_lt_of_le (by norm_num1) hCL.2.1
  refine ⟨le_trans (by norm_num1) hCL.1, hHT.1, hHT.2, le_trans hCL.2.2.1 (by norm_num1), ?_, ?_,
    ?_⟩
  · exact exactDelta_ge_of_bounds bin6
      (by dsimp only [bin6]; norm_num1) (by dsimp only [bin6, LayerBinData.W0]; norm_num1)
      (by norm_num1) hCL.1 hcL_pos hCL.2.2.1
      (by simp only [bin6, binDeltaLoNat, LayerBinData.W0]; norm_num1)
  · exact exactPhiV_le_of_bounds bin6
      (by dsimp only [bin6]; norm_num1) (by dsimp only [bin6, LayerBinData.W2]; norm_num1)
      (by norm_num1) hHT.1 (by norm_num1) hCL.2.1
      (by dsimp only [bin6, LayerBinData.W2]; norm_num1)
  · exact exactCT_le_of_bounds bin6
      (by dsimp only [bin6]; norm_num1) (by dsimp only [bin6, LayerBinData.W0]; norm_num1)
      (by norm_num1) hHT.2 (by norm_num1) hCL.2.1
      (by dsimp only [bin6, LayerBinData.W0]; norm_num1)

/-- Layer-cake bin 7 on `[1997/2000, 999/1000]` matching `lts/run.py` row 7. -/
noncomputable def bin7 : LayerBinData where
  zl := (1997 : ℝ) / 2000
  zh := (999 : ℝ) / 1000
  wm := 1
  a := (99121 : ℝ) / 100000
  ell := (10947 : ℝ) / 10000
  t0 := (737 : ℝ) / 100000
  tauV := (669 : ℝ) / 100000
  tauT := (169 : ℝ) / 100000
  B := (1441 : ℝ) / 1250
  betaL := (347 : ℝ) / 1000
  rEta := (3479 : ℝ) / 100000
  theta := (2433 : ℝ) / 10000
  gammaF := (173 : ℝ) / 250
  D := (700891 : ℝ) / 500000
  cDip := (2203 : ℝ) / 50000
  cStar := (2587 : ℝ) / 25
  Lb0 := (87749 : ℝ) / 40000
  Lb1 := (1681053 : ℝ) / 1000000
  Lb2 := (1310857 : ℝ) / 1000000
  Lb3 := (485387 : ℝ) / 500000
  Lb4 := (78763 : ℝ) / 125000
  pStarHi := (150382262641 : ℝ) / 100000000
  logC0 := (216271 : ℝ) / 500000
  j1 := (1684299 : ℝ) / 1000000
  j0 := (1159833 : ℝ) / 1000000
  sqA0k := (32513807 : ℝ) / 25000000
  sqA2k := (427143 : ℝ) / 800000
  sqJ1 := (55013167 : ℝ) / 50000000

private lemma bin7_log_ladder :
    Real.log (1 / (1 - bin7.etaB (1 - bin7.t0))) ≤ bin7.Lb0 ∧
    Real.log (1 / (1 - bin7.etaB (95 / 100))) ≤ bin7.Lb1 ∧
    Real.log (1 / (1 - bin7.etaB (90 / 100))) ≤ bin7.Lb2 ∧
    Real.log (1 / (1 - bin7.etaB (83 / 100))) ≤ bin7.Lb3 ∧
    Real.log (1 / (1 - bin7.etaB (72 / 100))) ≤ bin7.Lb4 :=
  ⟨log_le_of_expTaylor5_sq6 ((5174355887 : ℝ) / 5000000000) ((5354791769 : ℝ) / 5000000000)
  ((2293903591 : ℝ) / 2000000000) ((3288746053 : ℝ) / 2500000000) ((17305360961 : ℝ) / 10000000000)
  ((29947551799 : ℝ) / 10000000000)
      (by dsimp only [bin7, LayerBinData.etaB]; norm_num1) (by dsimp only [bin7]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin7, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin7, LayerBinData.etaB]; norm_num1),
   log_le_of_expTaylor5_sq6 ((2053228913 : ℝ) / 2000000000) ((5269686211 : ℝ) / 5000000000)
   ((694239819 : ℝ) / 625000000) ((385575141 : ℝ) / 312500000) ((1522362259 : ℝ) / 1000000000)
   ((5793967119 : ℝ) / 2500000000)
      (by dsimp only [bin7, LayerBinData.etaB]; norm_num1) (by dsimp only [bin7]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin7, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin7, LayerBinData.etaB]; norm_num1),
   log_le_of_expTaylor5_sq6 ((10206933391 : ℝ) / 10000000000) ((2604537231 : ℝ) / 2500000000)
   ((108537827 : ℝ) / 100000000) ((11780459889 : ℝ) / 10000000000) ((13877923519 : ℝ) / 10000000000)
   ((19259676119 : ℝ) / 10000000000)
      (by dsimp only [bin7, LayerBinData.etaB]; norm_num1) (by dsimp only [bin7]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin7, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin7, LayerBinData.etaB]; norm_num1),
   log_le_of_expTaylor5_sq6 ((10152839669 : ℝ) / 10000000000) ((5154007667 : ℝ) / 5000000000)
   ((2656379503 : ℝ) / 2500000000) ((5645081651 : ℝ) / 5000000000) ((6373389369 : ℝ) / 5000000000)
   ((16248036819 : ℝ) / 10000000000)
      (by dsimp only [bin7, LayerBinData.etaB]; norm_num1) (by dsimp only [bin7]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin7, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin7, LayerBinData.etaB]; norm_num1),
   log_le_of_expTaylor5_sq6 ((10098940001 : ℝ) / 10000000000) ((5099429457 : ℝ) / 5000000000)
   ((5200836157 : ℝ) / 5000000000) ((2704869673 : ℝ) / 2500000000) ((2926527979 : ℝ) / 2500000000)
   ((6851652809 : ℝ) / 5000000000)
      (by dsimp only [bin7, LayerBinData.etaB]; norm_num1) (by dsimp only [bin7]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin7, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin7, LayerBinData.etaB]; norm_num1)⟩

private lemma bin7_ladder_P :
    (((3 / (4 * bin7.t0)) / 3) * ((6 / 5 : ℝ) / ((95 / 100 : ℝ) * bin7.rEta) +
      bin7.ladderC (1 - bin7.t0) bin7.Lb0) ≤ bin7.pStarHi) ∧
    (((3 / (4 * bin7.t0)) / 3) * ((6 / 5 : ℝ) / ((90 / 100 : ℝ) * bin7.rEta) +
      bin7.ladderC (95 / 100) bin7.Lb1) ≤ bin7.pStarHi) ∧
    (((3 * (bin7.dMin (90 / 100) - bin7.t0) / bin7.dMin (90 / 100) ^ 2) / 3) *
      ((6 / 5 : ℝ) / ((83 / 100 : ℝ) * bin7.rEta) + bin7.ladderC (90 / 100) bin7.Lb2) ≤
      bin7.pStarHi) ∧
    (((3 * (bin7.dMin (83 / 100) - bin7.t0) / bin7.dMin (83 / 100) ^ 2) / 3) *
      ((6 / 5 : ℝ) / ((72 / 100 : ℝ) * bin7.rEta) + bin7.ladderC (83 / 100) bin7.Lb3) ≤
      bin7.pStarHi) ∧
    (((3 * (bin7.dMin (72 / 100) - bin7.t0) / bin7.dMin (72 / 100) ^ 2) / 3) *
      ((6 / 5 : ℝ) / (bin7.mMin * bin7.rEta) + bin7.ladderC (72 / 100) bin7.Lb4) ≤
        bin7.pStarHi) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold LayerBinData.ladderC
    exact ladder_level_bound
      (by
        dsimp only [bin7]; norm_num1)
      (by
        dsimp only [bin7]; norm_num1)
      (by
        dsimp only [bin7, LayerBinData.etaB]; norm_num1)
  · unfold LayerBinData.ladderC
    exact ladder_level_bound
      (by
        dsimp only [bin7]; norm_num1)
      (by
        dsimp only [bin7]; norm_num1)
      (by
        dsimp only [bin7, LayerBinData.etaB]; norm_num1)
  · unfold LayerBinData.ladderC
    exact ladder_level_bound
      (by
        dsimp only [bin7, LayerBinData.dMin]; norm_num1)
      (by
        dsimp only [bin7, LayerBinData.dMin]; norm_num1)
      (by
        dsimp only [bin7, LayerBinData.dMin, LayerBinData.etaB]; norm_num1)
  · unfold LayerBinData.ladderC
    exact ladder_level_bound
      (by
        dsimp only [bin7, LayerBinData.dMin]; norm_num1)
      (by
        dsimp only [bin7, LayerBinData.dMin]; norm_num1)
      (by
        dsimp only [bin7, LayerBinData.dMin, LayerBinData.etaB]; norm_num1)
  · unfold LayerBinData.ladderC
    exact ladder_level_bound
      (by
        dsimp only [bin7, LayerBinData.dMin]; norm_num1)
      (by
        dsimp only [bin7, LayerBinData.dMin, LayerBinData.mMin]; norm_num1)
      (by
        dsimp only [bin7, LayerBinData.dMin, LayerBinData.mMin, LayerBinData.etaB]; norm_num1)

private lemma bin7_log_transport :
    Real.log bin7.c0m ≤ bin7.logC0 ∧
    Real.log (bin7.c0m / bin7.b0m) ≤ bin7.j1 ∧
    Real.log (1 + 2 * bin7.ell) ≤ bin7.j0 :=
  ⟨log_le_of_expTaylor5_sq6 ((10067813587 : ℝ) / 10000000000) ((5068043521 : ℝ) / 5000000000)
  ((2568506513 : ℝ) / 2500000000) ((10555561131 : ℝ) / 10000000000) ((11141987079 : ℝ) /
  10000000000) ((6207193803 : ℝ) / 5000000000)
      (by dsimp only [bin7, LayerBinData.c0m, LayerBinData.rLow]; norm_num1)
        (by dsimp only [bin7]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin7, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin7, LayerBinData.c0m, LayerBinData.rLow]; norm_num1),
   log_le_of_expTaylor5_sq6 ((641666579 : ℝ) / 625000000) ((2635110391 : ℝ) / 2500000000)
   ((2777522709 : ℝ) / 2500000000) ((6171705919 : ℝ) / 5000000000) ((761799079 : ℝ) / 500000000)
   ((2321351347 : ℝ) / 1000000000)
      (by dsimp only [bin7, LayerBinData.c0m, LayerBinData.rLow,
        LayerBinData.b0m]; norm_num1) (by dsimp only [bin7]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin7, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin7, LayerBinData.c0m, LayerBinData.rLow, LayerBinData.b0m]; norm_num1),
   log_le_of_expTaylor5_sq6 ((1272859497 : ℝ) / 1250000000) ((5184548157 : ℝ) / 5000000000)
   ((2687953959 : ℝ) / 2500000000) ((11560154377 : ℝ) / 10000000000) ((6681858461 : ℝ) / 5000000000)
   ((17858892997 : ℝ) / 10000000000)
      (by dsimp only [bin7]; norm_num1) (by dsimp only [bin7]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin7, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin7]; norm_num1)⟩

private lemma bin7_envelopes_and_sqrts :
    A0New bin7.D bin7.b0m bin7.c0m ≤ bin7.A0Hi ∧
    A2New bin7.D bin7.b2m ≤ bin7.A2Hi ∧
    Real.sqrt (bin7.A0Hi / bin7.k) ≤ bin7.sqA0k ∧
    Real.sqrt (bin7.A2Hi / bin7.k) ≤ bin7.sqA2k ∧
    Real.sqrt ((1 + 3 * bin7.j1) / 5) ≤ bin7.sqJ1 := by
  have hD_pos : 0 < bin7.D := by dsimp only [bin7]; norm_num1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold LayerBinData.A0Hi
    exact A0New_le_rational_bound hD_pos
      (by dsimp only [bin7, LayerBinData.b0m]; norm_num1)
      (by dsimp only [bin7, LayerBinData.b0m]; norm_num1)
      (by dsimp only [bin7, LayerBinData.c0m, LayerBinData.rLow]; norm_num1)
      s3LoCert_pos s3LoCert_le_sqrt3 M0Const_le_M0HiCert bin7_log_transport.1
  · unfold LayerBinData.A2Hi
    exact A2New_le_rational_bound hD_pos
      (by dsimp only [bin7, LayerBinData.b2m]; norm_num1)
      (by dsimp only [bin7, LayerBinData.b2m]; norm_num1)
      s3LoCert_pos s3LoCert_le_sqrt3
  · rw [A0Hi_div_k_eq bin7 hD_pos.ne']
    exact sqrt_le_of_le_sq (by dsimp only [bin7]; norm_num1)
      (by dsimp only [bin7, LayerBinData.b0m, s3LoCert, M0HiCert]; norm_num1)
  · rw [A2Hi_div_k_eq bin7 hD_pos.ne']
    exact sqrt_le_of_le_sq (by dsimp only [bin7]; norm_num1)
      (by dsimp only [bin7, LayerBinData.b2m, s3LoCert]; norm_num1)
  · exact sqrt_le_of_le_sq (by dsimp only [bin7]; norm_num1) (by dsimp only [bin7]; norm_num1)

theorem bin7_valid : BinCertificateValid bin7 := by
  have hz : 0 < bin7.zl ∧ bin7.zl < bin7.zh ∧ bin7.zh ≤ 1 :=
    ⟨by dsimp only [bin7]; norm_num1,
    by dsimp only [bin7]; norm_num1,
    by dsimp only [bin7]; norm_num1⟩
  have hgeom : 0 < bin7.a ∧ bin7.a < 1 ∧ 1 < bin7.ell ∧ bin7.ell < bin7.D ∧ bin7.ell < bin7.B ∧
    bin7.D ^ 2 ≤ 2 * bin7.a ^ 2 :=
    ⟨by dsimp only [bin7]; norm_num1,
      by dsimp only [bin7]; norm_num1,
      by dsimp only [bin7]; norm_num1,
      by dsimp only [bin7]; norm_num1,
      by dsimp only [bin7]; norm_num1,
      by dsimp only [bin7]; norm_num1⟩
  have hpos : 0 < bin7.t0 ∧ bin7.t0 < (1 : ℝ) / 3 ∧ 0 < bin7.tauV ∧ 0 < bin7.tauT ∧ 0 < bin7.betaL ∧
      0 < bin7.rEta ∧ 0 < bin7.theta ∧ bin7.theta < 1 ∧ 0 < bin7.gammaF :=
    ⟨by dsimp only [bin7]; norm_num1,
      by dsimp only [bin7]; norm_num1,
      by dsimp only [bin7]; norm_num1,
      by dsimp only [bin7]; norm_num1,
      by dsimp only [bin7]; norm_num1,
      by dsimp only [bin7]; norm_num1,
      by dsimp only [bin7]; norm_num1,
      by dsimp only [bin7]; norm_num1,
      by dsimp only [bin7]; norm_num1⟩
  have hpLo : 0 < bin7.pLo := by
    dsimp only [bin7, LayerBinData.pLo, LayerBinData.k, LayerBinData.ul]; norm_num1
  have hb0Lo : 0 < bin7.b0Lo := by dsimp only [bin7, LayerBinData.b0Lo, eps0Cert]; norm_num1
  have hP := bin7_ladder_P
  have hE := bin7_envelopes_and_sqrts
  exact {
    z_range := hz
    w_range := ⟨by dsimp only [bin7]; norm_num1, by dsimp only [bin7]; norm_num1⟩
    geom := hgeom
    pos_params := hpos
    pLo_pos := hpLo
    dip_valid := ⟨by dsimp only [bin7]; norm_num1,
      by dsimp only [bin7]; norm_num1,
      by dsimp only [bin7]; norm_num1,
      by dsimp only [bin7, LayerBinData.etaV]; norm_num1⟩
    rLow_pos := by dsimp only [bin7, LayerBinData.rLow]; norm_num1
    ladder_cuts := ⟨by dsimp only [bin7, LayerBinData.mMin]; norm_num1,
      by norm_num1,
      by norm_num1,
      by norm_num1,
      by dsimp only [bin7]; norm_num1⟩
    eta_lt_one := ⟨by dsimp only [bin7, LayerBinData.etaB]; norm_num1,
      by dsimp only [bin7, LayerBinData.etaB]; norm_num1,
      by dsimp only [bin7, LayerBinData.etaB]; norm_num1,
      by dsimp only [bin7, LayerBinData.etaB]; norm_num1,
      by dsimp only [bin7, LayerBinData.etaB]; norm_num1⟩
    log_ladder := bin7_log_ladder
    ladder_dMin := ⟨by dsimp only [bin7, LayerBinData.dMin]; norm_num1,
      by dsimp only [bin7, LayerBinData.dMin]; norm_num1,
      by dsimp only [bin7, LayerBinData.dMin]; norm_num1⟩
    P0_le := hP.1
    P1_le := hP.2.1
    P2_le := hP.2.2.1
    P3_le := hP.2.2.2.1
    P4_le := hP.2.2.2.2
    transport_domain := ⟨by dsimp only [bin7, LayerBinData.b0m]; norm_num1,
      by dsimp only [bin7, LayerBinData.b0m]; norm_num1,
      by dsimp only [bin7, LayerBinData.c0m, LayerBinData.rLow]; norm_num1⟩
    log_transport := bin7_log_transport
    A0_bound := hE.1
    A2_bound := hE.2.1
    sqrt_bounds := ⟨hE.2.2.1, hE.2.2.2.1, hE.2.2.2.2⟩
    b0Lo_pos := hb0Lo
    walls_pos := walls_pos_of_basic bin7 hz.1 hz.2.1 (lt_trans
      (lt_trans zero_lt_one hgeom.2.2.1) hgeom.2.2.2.1)
      hgeom.2.2.1 (lt_trans (lt_trans zero_lt_one hgeom.2.2.1) hgeom.2.2.2.2.1)
      hpos.2.2.1 hpos.2.2.2.1 hpos.2.2.2.2.1 hpos.2.2.2.2.2.2.1 hpos.2.2.2.2.2.2.2.1
      hpLo (by dsimp only [bin7]; norm_num1) (by dsimp only [bin7]; norm_num1)
        (by dsimp only [bin7]; norm_num1) hb0Lo
  }

private lemma bin7_cI_and_cL :
    ((11607348254147775287038203261 : ℝ) / 200000000000000000000000000000) ≤ bin7.cILo ∧
    ((1319955763643576237 : ℝ) / 500000000000000) ≤ bin7.cLHi ∧
    bin7.cLHi ≤ ((1319955763643576284882000126408363 : ℝ) / 500000000000000000000000000000) ∧
    ((746780859334359839 : ℝ) / 1000000000000000) ≤ bin7.CXHi ∧
    bin7.CXHi ≤ ((4667380370839749 : ℝ) / 6250000000000) ∧
    ((186917548332223 : ℝ) / 500000000000000) ≤ bin7.b0Lo := by
  have hcI : ((11607348254147775287038203261 : ℝ) / 200000000000000000000000000000) ≤ bin7.cILo :=
    cILo_ge_of_bounds bin7 ((28902471147007308510512048261 : ℝ) /
      500000000000000000000000000000) (by dsimp only [bin7]; norm_num1)
      (by dsimp only [bin7, LayerBinData.pLo, LayerBinData.k, LayerBinData.ul]; norm_num1)
      (by dsimp only [bin7]; norm_num1)
  have hCX_lo : ((746780859334359839 : ℝ) / 1000000000000000) ≤ bin7.CXHi := by
    dsimp only [bin7, LayerBinData.CXHi, LayerBinData.k, LayerBinData.ul]; norm_num1
  have hCX_hi30 : bin7.CXHi ≤ ((46673803708397489953007720792121 : ℝ) /
    62500000000000000000000000000) := by
    dsimp only [bin7, LayerBinData.CXHi, LayerBinData.k, LayerBinData.ul]; norm_num1
  have hCX_hi15 : bin7.CXHi ≤ ((4667380370839749 : ℝ) /
    6250000000000) := le_trans hCX_hi30 (by norm_num1)
  have hxL_lo : ((883763789031841 : ℝ) / 250000000000000) ≤ bin7.xLHi := by
    dsimp only [bin7, LayerBinData.xLHi, LayerBinData.b0Lo, eps0Cert]; norm_num1
  have hxL_hi30 : bin7.xLHi ≤ ((1767527578063682063407040636499 : ℝ) /
    500000000000000000000000000000) := by
    dsimp only [bin7, LayerBinData.xLHi, LayerBinData.b0Lo, eps0Cert]; norm_num1
  have hcL := cLHi_bounds_of_factors bin7 ((1319955763643576237 : ℝ) /
    500000000000000) ((1319955763643576284882000126408363 : ℝ) / 500000000000000000000000000000)
    (by norm_num1) hCX_lo hCX_hi30 (by norm_num1) hxL_lo hxL_hi30 (by norm_num1) (by norm_num1)
  have hb0 : ((186917548332223 : ℝ) / 500000000000000) ≤ bin7.b0Lo := by
    dsimp only [bin7, LayerBinData.b0Lo, eps0Cert]; norm_num1
  exact ⟨hcI, hcL.1, hcL.2, hCX_lo, hCX_hi15, hb0⟩

private lemma bin7_Hv_and_HT :
    bin7.Hv ≤ ((2354217691 : ℝ) / 200000) ∧
    bin7.HTHi ≤ ((4290769991 : ℝ) / 1000000) := by
  have hCL := bin7_cI_and_cL
  have hHv : bin7.Hv ≤ ((2354217691 : ℝ) / 200000) :=
    Hv_le_of_bounds bin7 ((633565050498713 : ℝ) / 200000000000) ((1078687798001129 : ℝ) /
    1000000000000) ((110821704526053 : ℝ) / 50000000000)
      (by dsimp only [bin7, LayerBinData.F0]; norm_num1)
      (by dsimp only [bin7, LayerBinData.CE, LayerBinData.k]; norm_num1)
      (by dsimp only [bin7, LayerBinData.Bv, LayerBinData.Tosc, sq1140Cert]; norm_num1)
      (by norm_num1)
  have hxT : bin7.xTHi ≤ ((918915779003787 : ℝ) / 200000000000000) :=
    xTHi_le_of_bounds bin7 ((186917548332223 : ℝ) / 500000000000000) ((474280453341821 : ℝ) /
    1000000000000000)
      (by dsimp only [bin7, LayerBinData.uh]; norm_num1) (by dsimp only [bin7]; norm_num1)
        (by dsimp only [bin7]; norm_num1)
      (by norm_num1) hCL.2.2.2.2.2 (by norm_num1)
      (by dsimp only [bin7, LayerBinData.CTsqHi, eps0Cert]; norm_num1)
      (by dsimp only [bin7, LayerBinData.uh]; norm_num1)
  have hHT : bin7.HTHi ≤ ((4290769991 : ℝ) / 1000000) :=
    HTHi_le_of_bounds bin7 ((11161792177 : ℝ) / 125000000000) ((859537120967061 : ℝ) /
    1000000000000)
      ((4667380370839749 : ℝ) / 6250000000000) ((918915779003787 : ℝ) / 200000000000000)
      (by dsimp only [bin7, LayerBinData.pHi, LayerBinData.k, LayerBinData.uh]; norm_num1)
      (by dsimp only [bin7, LayerBinData.BTHi, LayerBinData.k, sq32Cert]; norm_num1)
      (le_trans (by norm_num1) hCL.2.2.2.1) hCL.2.2.2.2.1
      (by norm_num1) hxT (by norm_num1)
  exact ⟨hHv, hHT⟩

theorem bin7_wall_and_delta_bounds :
    (5803674127 : ℝ) / 100000000000 ≤ bin7.cILo ∧
    bin7.Hv ≤ (2354217691 : ℝ) / 200000 ∧
    bin7.HTHi ≤ (4290769991 : ℝ) / 1000000 ∧
    bin7.cLHi ≤ (329988941 : ℝ) / 125000 ∧
    binDeltaLoNat 7 ≤ bin7.exactDelta ∧
    bin7.exactPhiV ≤ (8333981 : ℝ) / 1000000000000 ∧
    bin7.exactCT ≤ (1522797 : ℝ) / 500000000000 := by
  have hCL := bin7_cI_and_cL
  have hHT := bin7_Hv_and_HT
  have hcL_pos : 0 < bin7.cLHi := lt_of_lt_of_le (by norm_num1) hCL.2.1
  refine ⟨le_trans (by norm_num1) hCL.1, hHT.1, hHT.2, le_trans hCL.2.2.1 (by norm_num1), ?_, ?_,
    ?_⟩
  · exact exactDelta_ge_of_bounds bin7
      (by dsimp only [bin7]; norm_num1) (by dsimp only [bin7, LayerBinData.W0]; norm_num1)
      (by norm_num1) hCL.1 hcL_pos hCL.2.2.1
      (by simp only [bin7, binDeltaLoNat, LayerBinData.W0]; norm_num1)
  · exact exactPhiV_le_of_bounds bin7
      (by dsimp only [bin7]; norm_num1) (by dsimp only [bin7, LayerBinData.W2]; norm_num1)
      (by norm_num1) hHT.1 (by norm_num1) hCL.2.1
      (by dsimp only [bin7, LayerBinData.W2]; norm_num1)
  · exact exactCT_le_of_bounds bin7
      (by dsimp only [bin7]; norm_num1) (by dsimp only [bin7, LayerBinData.W0]; norm_num1)
      (by norm_num1) hHT.2 (by norm_num1) hCL.2.1
      (by dsimp only [bin7, LayerBinData.W0]; norm_num1)

/-- Layer-cake bin 8 on `[999/1000, 1999/2000]` matching `lts/run.py` row 8. -/
noncomputable def bin8 : LayerBinData where
  zl := (999 : ℝ) / 1000
  zh := (1999 : ℝ) / 2000
  wm := 1
  a := (99111 : ℝ) / 100000
  ell := (2189 : ℝ) / 2000
  t0 := (181 : ℝ) / 25000
  tauV := (661 : ℝ) / 100000
  tauT := (7 : ℝ) / 4000
  B := (11547 : ℝ) / 10000
  betaL := (183 : ℝ) / 500
  rEta := (3533 : ℝ) / 100000
  theta := (2423 : ℝ) / 10000
  gammaF := (339 : ℝ) / 500
  D := (1401641 : ℝ) / 1000000
  cDip := (179 : ℝ) / 4000
  cStar := (103539 : ℝ) / 1000
  Lb0 := (2167059 : ℝ) / 1000000
  Lb1 := (832607 : ℝ) / 500000
  Lb2 := (130101 : ℝ) / 100000
  Lb3 := (482401 : ℝ) / 500000
  Lb4 := (626903 : ℝ) / 1000000
  pStarHi := (75163087611 : ℝ) / 50000000
  logC0 := (433697 : ℝ) / 1000000
  j1 := (1685357 : ℝ) / 1000000
  j0 := (289927 : ℝ) / 250000
  sqA0k := (65058533 : ℝ) / 50000000
  sqA2k := (53387501 : ℝ) / 100000000
  sqJ1 := (55027589 : ℝ) / 50000000

private lemma bin8_log_ladder :
    Real.log (1 / (1 - bin8.etaB (1 - bin8.t0))) ≤ bin8.Lb0 ∧
    Real.log (1 / (1 - bin8.etaB (95 / 100))) ≤ bin8.Lb1 ∧
    Real.log (1 / (1 - bin8.etaB (90 / 100))) ≤ bin8.Lb2 ∧
    Real.log (1 / (1 - bin8.etaB (83 / 100))) ≤ bin8.Lb3 ∧
    Real.log (1 / (1 - bin8.etaB (72 / 100))) ≤ bin8.Lb4 :=
  ⟨log_le_of_expTaylor5_sq6 ((10344400817 : ℝ) / 10000000000) ((5350331413 : ℝ) / 5000000000)
  ((11450418491 : ℝ) / 10000000000) ((13111208361 : ℝ) / 10000000000) ((4297594617 : ℝ) /
  2500000000) ((29550911187 : ℝ) / 10000000000)
      (by dsimp only [bin8, LayerBinData.etaB]; norm_num1) (by dsimp only [bin8]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin8, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin8, LayerBinData.etaB]; norm_num1),
   log_le_of_expTaylor5_sq6 ((10263604169 : ℝ) / 10000000000) ((10534157053 : ℝ) / 10000000000)
   ((11096846481 : ℝ) / 10000000000) ((6157000091 : ℝ) / 5000000000) ((947716253 : ℝ) / 625000000)
   ((11496526031 : ℝ) / 5000000000)
      (by dsimp only [bin8, LayerBinData.etaB]; norm_num1) (by dsimp only [bin8]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin8, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin8, LayerBinData.etaB]; norm_num1),
   log_le_of_expTaylor5_sq6 ((10205363079 : ℝ) / 10000000000) ((10414943557 : ℝ) / 10000000000)
   ((10847104929 : ℝ) / 10000000000) ((5882984267 : ℝ) / 5000000000) ((6921900777 : ℝ) / 5000000000)
   ((9582542073 : ℝ) / 5000000000)
      (by dsimp only [bin8, LayerBinData.etaB]; norm_num1) (by dsimp only [bin8]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin8, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin8, LayerBinData.etaB]; norm_num1),
   log_le_of_expTaylor5_sq6 ((5075946163 : ℝ) / 5000000000) ((10306091779 : ℝ) / 10000000000)
   ((424862111 : ℝ) / 400000000) ((2256347667 : ℝ) / 2000000000) ((2545552397 : ℝ) / 2000000000)
   ((8099796257 : ℝ) / 5000000000)
      (by dsimp only [bin8, LayerBinData.etaB]; norm_num1) (by dsimp only [bin8]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin8, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin8, LayerBinData.etaB]; norm_num1),
   log_le_of_expTaylor5_sq6 ((10098434909 : ℝ) / 10000000000) ((10197838761 : ℝ) / 10000000000)
   ((10399591539 : ℝ) / 10000000000) ((10815150417 : ℝ) / 10000000000) ((5848373927 : ℝ) /
   5000000000) ((3420347759 : ℝ) / 2500000000)
      (by dsimp only [bin8, LayerBinData.etaB]; norm_num1) (by dsimp only [bin8]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin8, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin8, LayerBinData.etaB]; norm_num1)⟩

private lemma bin8_ladder_P :
    (((3 / (4 * bin8.t0)) / 3) * ((6 / 5 : ℝ) / ((95 / 100 : ℝ) * bin8.rEta) +
      bin8.ladderC (1 - bin8.t0) bin8.Lb0) ≤ bin8.pStarHi) ∧
    (((3 / (4 * bin8.t0)) / 3) * ((6 / 5 : ℝ) / ((90 / 100 : ℝ) * bin8.rEta) +
      bin8.ladderC (95 / 100) bin8.Lb1) ≤ bin8.pStarHi) ∧
    (((3 * (bin8.dMin (90 / 100) - bin8.t0) / bin8.dMin (90 / 100) ^ 2) / 3) *
      ((6 / 5 : ℝ) / ((83 / 100 : ℝ) * bin8.rEta) + bin8.ladderC (90 / 100) bin8.Lb2) ≤
      bin8.pStarHi) ∧
    (((3 * (bin8.dMin (83 / 100) - bin8.t0) / bin8.dMin (83 / 100) ^ 2) / 3) *
      ((6 / 5 : ℝ) / ((72 / 100 : ℝ) * bin8.rEta) + bin8.ladderC (83 / 100) bin8.Lb3) ≤
      bin8.pStarHi) ∧
    (((3 * (bin8.dMin (72 / 100) - bin8.t0) / bin8.dMin (72 / 100) ^ 2) / 3) *
      ((6 / 5 : ℝ) / (bin8.mMin * bin8.rEta) + bin8.ladderC (72 / 100) bin8.Lb4) ≤
        bin8.pStarHi) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold LayerBinData.ladderC
    exact ladder_level_bound
      (by
        dsimp only [bin8]; norm_num1)
      (by
        dsimp only [bin8]; norm_num1)
      (by
        dsimp only [bin8, LayerBinData.etaB]; norm_num1)
  · unfold LayerBinData.ladderC
    exact ladder_level_bound
      (by
        dsimp only [bin8]; norm_num1)
      (by
        dsimp only [bin8]; norm_num1)
      (by
        dsimp only [bin8, LayerBinData.etaB]; norm_num1)
  · unfold LayerBinData.ladderC
    exact ladder_level_bound
      (by
        dsimp only [bin8, LayerBinData.dMin]; norm_num1)
      (by
        dsimp only [bin8, LayerBinData.dMin]; norm_num1)
      (by
        dsimp only [bin8, LayerBinData.dMin, LayerBinData.etaB]; norm_num1)
  · unfold LayerBinData.ladderC
    exact ladder_level_bound
      (by
        dsimp only [bin8, LayerBinData.dMin]; norm_num1)
      (by
        dsimp only [bin8, LayerBinData.dMin]; norm_num1)
      (by
        dsimp only [bin8, LayerBinData.dMin, LayerBinData.etaB]; norm_num1)
  · unfold LayerBinData.ladderC
    exact ladder_level_bound
      (by
        dsimp only [bin8, LayerBinData.dMin]; norm_num1)
      (by
        dsimp only [bin8, LayerBinData.dMin, LayerBinData.mMin]; norm_num1)
      (by
        dsimp only [bin8, LayerBinData.dMin, LayerBinData.mMin, LayerBinData.etaB]; norm_num1)

private lemma bin8_log_transport :
    Real.log bin8.c0m ≤ bin8.logC0 ∧
    Real.log (bin8.c0m / bin8.b0m) ≤ bin8.j1 ∧
    Real.log (1 + 2 * bin8.ell) ≤ bin8.j0 :=
  ⟨log_le_of_expTaylor5_sq6 ((10067995281 : ℝ) / 10000000000) ((10136452897 : ℝ) / 10000000000)
  ((10274767733 : ℝ) / 10000000000) ((2639271299 : ℝ) / 2500000000) ((11145204783 : ℝ) /
  10000000000) ((2484311793 : ℝ) / 2000000000)
      (by dsimp only [bin8, LayerBinData.c0m, LayerBinData.rLow]; norm_num1)
        (by dsimp only [bin8]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin8, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin8, LayerBinData.c0m, LayerBinData.rLow]; norm_num1),
   log_le_of_expTaylor5_sq6 ((10266834987 : ℝ) / 10000000000) ((2108158013 : ℝ) / 2000000000)
   ((11110825519 : ℝ) / 10000000000) ((12345044371 : ℝ) / 10000000000) ((3810003013 : ℝ) /
   2500000000) ((11612898367 : ℝ) / 5000000000)
      (by dsimp only [bin8, LayerBinData.c0m, LayerBinData.rLow,
        LayerBinData.b0m]; norm_num1) (by dsimp only [bin8]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin8, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin8, LayerBinData.c0m, LayerBinData.rLow, LayerBinData.b0m]; norm_num1),
   log_le_of_expTaylor5_sq6 ((10182856087 : ℝ) / 10000000000) ((162016497 : ℝ) / 156250000)
   ((5375865917 : ℝ) / 5000000000) ((11559973743 : ℝ) / 10000000000) ((13363299293 : ℝ) /
   10000000000) ((17857776799 : ℝ) / 10000000000)
      (by dsimp only [bin8]; norm_num1) (by dsimp only [bin8]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin8, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin8]; norm_num1)⟩

private lemma bin8_envelopes_and_sqrts :
    A0New bin8.D bin8.b0m bin8.c0m ≤ bin8.A0Hi ∧
    A2New bin8.D bin8.b2m ≤ bin8.A2Hi ∧
    Real.sqrt (bin8.A0Hi / bin8.k) ≤ bin8.sqA0k ∧
    Real.sqrt (bin8.A2Hi / bin8.k) ≤ bin8.sqA2k ∧
    Real.sqrt ((1 + 3 * bin8.j1) / 5) ≤ bin8.sqJ1 := by
  have hD_pos : 0 < bin8.D := by dsimp only [bin8]; norm_num1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold LayerBinData.A0Hi
    exact A0New_le_rational_bound hD_pos
      (by dsimp only [bin8, LayerBinData.b0m]; norm_num1)
      (by dsimp only [bin8, LayerBinData.b0m]; norm_num1)
      (by dsimp only [bin8, LayerBinData.c0m, LayerBinData.rLow]; norm_num1)
      s3LoCert_pos s3LoCert_le_sqrt3 M0Const_le_M0HiCert bin8_log_transport.1
  · unfold LayerBinData.A2Hi
    exact A2New_le_rational_bound hD_pos
      (by dsimp only [bin8, LayerBinData.b2m]; norm_num1)
      (by dsimp only [bin8, LayerBinData.b2m]; norm_num1)
      s3LoCert_pos s3LoCert_le_sqrt3
  · rw [A0Hi_div_k_eq bin8 hD_pos.ne']
    exact sqrt_le_of_le_sq (by dsimp only [bin8]; norm_num1)
      (by dsimp only [bin8, LayerBinData.b0m, s3LoCert, M0HiCert]; norm_num1)
  · rw [A2Hi_div_k_eq bin8 hD_pos.ne']
    exact sqrt_le_of_le_sq (by dsimp only [bin8]; norm_num1)
      (by dsimp only [bin8, LayerBinData.b2m, s3LoCert]; norm_num1)
  · exact sqrt_le_of_le_sq (by dsimp only [bin8]; norm_num1) (by dsimp only [bin8]; norm_num1)

theorem bin8_valid : BinCertificateValid bin8 := by
  have hz : 0 < bin8.zl ∧ bin8.zl < bin8.zh ∧ bin8.zh ≤ 1 :=
    ⟨by dsimp only [bin8]; norm_num1,
    by dsimp only [bin8]; norm_num1,
    by dsimp only [bin8]; norm_num1⟩
  have hgeom : 0 < bin8.a ∧ bin8.a < 1 ∧ 1 < bin8.ell ∧ bin8.ell < bin8.D ∧ bin8.ell < bin8.B ∧
    bin8.D ^ 2 ≤ 2 * bin8.a ^ 2 :=
    ⟨by dsimp only [bin8]; norm_num1,
      by dsimp only [bin8]; norm_num1,
      by dsimp only [bin8]; norm_num1,
      by dsimp only [bin8]; norm_num1,
      by dsimp only [bin8]; norm_num1,
      by dsimp only [bin8]; norm_num1⟩
  have hpos : 0 < bin8.t0 ∧ bin8.t0 < (1 : ℝ) / 3 ∧ 0 < bin8.tauV ∧ 0 < bin8.tauT ∧ 0 < bin8.betaL ∧
      0 < bin8.rEta ∧ 0 < bin8.theta ∧ bin8.theta < 1 ∧ 0 < bin8.gammaF :=
    ⟨by dsimp only [bin8]; norm_num1,
      by dsimp only [bin8]; norm_num1,
      by dsimp only [bin8]; norm_num1,
      by dsimp only [bin8]; norm_num1,
      by dsimp only [bin8]; norm_num1,
      by dsimp only [bin8]; norm_num1,
      by dsimp only [bin8]; norm_num1,
      by dsimp only [bin8]; norm_num1,
      by dsimp only [bin8]; norm_num1⟩
  have hpLo : 0 < bin8.pLo := by
    dsimp only [bin8, LayerBinData.pLo, LayerBinData.k, LayerBinData.ul]; norm_num1
  have hb0Lo : 0 < bin8.b0Lo := by dsimp only [bin8, LayerBinData.b0Lo, eps0Cert]; norm_num1
  have hP := bin8_ladder_P
  have hE := bin8_envelopes_and_sqrts
  exact {
    z_range := hz
    w_range := ⟨by dsimp only [bin8]; norm_num1, by dsimp only [bin8]; norm_num1⟩
    geom := hgeom
    pos_params := hpos
    pLo_pos := hpLo
    dip_valid := ⟨by dsimp only [bin8]; norm_num1,
      by dsimp only [bin8]; norm_num1,
      by dsimp only [bin8]; norm_num1,
      by dsimp only [bin8, LayerBinData.etaV]; norm_num1⟩
    rLow_pos := by dsimp only [bin8, LayerBinData.rLow]; norm_num1
    ladder_cuts := ⟨by dsimp only [bin8, LayerBinData.mMin]; norm_num1,
      by norm_num1,
      by norm_num1,
      by norm_num1,
      by dsimp only [bin8]; norm_num1⟩
    eta_lt_one := ⟨by dsimp only [bin8, LayerBinData.etaB]; norm_num1,
      by dsimp only [bin8, LayerBinData.etaB]; norm_num1,
      by dsimp only [bin8, LayerBinData.etaB]; norm_num1,
      by dsimp only [bin8, LayerBinData.etaB]; norm_num1,
      by dsimp only [bin8, LayerBinData.etaB]; norm_num1⟩
    log_ladder := bin8_log_ladder
    ladder_dMin := ⟨by dsimp only [bin8, LayerBinData.dMin]; norm_num1,
      by dsimp only [bin8, LayerBinData.dMin]; norm_num1,
      by dsimp only [bin8, LayerBinData.dMin]; norm_num1⟩
    P0_le := hP.1
    P1_le := hP.2.1
    P2_le := hP.2.2.1
    P3_le := hP.2.2.2.1
    P4_le := hP.2.2.2.2
    transport_domain := ⟨by dsimp only [bin8, LayerBinData.b0m]; norm_num1,
      by dsimp only [bin8, LayerBinData.b0m]; norm_num1,
      by dsimp only [bin8, LayerBinData.c0m, LayerBinData.rLow]; norm_num1⟩
    log_transport := bin8_log_transport
    A0_bound := hE.1
    A2_bound := hE.2.1
    sqrt_bounds := ⟨hE.2.2.1, hE.2.2.2.1, hE.2.2.2.2⟩
    b0Lo_pos := hb0Lo
    walls_pos := walls_pos_of_basic bin8 hz.1 hz.2.1 (lt_trans
      (lt_trans zero_lt_one hgeom.2.2.1) hgeom.2.2.2.1)
      hgeom.2.2.1 (lt_trans (lt_trans zero_lt_one hgeom.2.2.1) hgeom.2.2.2.2.1)
      hpos.2.2.1 hpos.2.2.2.1 hpos.2.2.2.2.1 hpos.2.2.2.2.2.2.1 hpos.2.2.2.2.2.2.2.1
      hpLo (by dsimp only [bin8]; norm_num1) (by dsimp only [bin8]; norm_num1)
        (by dsimp only [bin8]; norm_num1) hb0Lo
  }

private lemma bin8_cI_and_cL :
    ((59427191663384261725725813517 : ℝ) / 1000000000000000000000000000000) ≤ bin8.cILo ∧
    ((2667557872771618599 : ℝ) / 1000000000000000) ≤ bin8.cLHi ∧
    bin8.cLHi ≤ ((2667557872771619349500552858930097 : ℝ) / 1000000000000000000000000000000) ∧
    ((756359410345026291 : ℝ) / 1000000000000000) ≤ bin8.CXHi ∧
    bin8.CXHi ≤ ((189089852586256573 : ℝ) / 250000000000000) ∧
    ((374211454607177 : ℝ) / 1000000000000000) ≤ bin8.b0Lo := by
  have hcI : ((59427191663384261725725813517 : ℝ) / 1000000000000000000000000000000) ≤ bin8.cILo :=
    cILo_ge_of_bounds bin8 ((59308426391135106646453781133 : ℝ) /
      1000000000000000000000000000000) (by dsimp only [bin8]; norm_num1)
      (by dsimp only [bin8, LayerBinData.pLo, LayerBinData.k, LayerBinData.ul]; norm_num1)
      (by dsimp only [bin8]; norm_num1)
  have hCX_lo : ((756359410345026291 : ℝ) / 1000000000000000) ≤ bin8.CXHi := by
    dsimp only [bin8, LayerBinData.CXHi, LayerBinData.k, LayerBinData.ul]; norm_num1
  have hCX_hi30 : bin8.CXHi ≤ ((756359410345026291792783287466633 : ℝ) /
    1000000000000000000000000000000) := by
    dsimp only [bin8, LayerBinData.CXHi, LayerBinData.k, LayerBinData.ul]; norm_num1
  have hCX_hi15 : bin8.CXHi ≤ ((189089852586256573 : ℝ) /
    250000000000000) := le_trans hCX_hi30 (by norm_num1)
  have hxL_lo : ((220427438024699 : ℝ) / 62500000000000) ≤ bin8.xLHi := by
    dsimp only [bin8, LayerBinData.xLHi, LayerBinData.b0Lo, eps0Cert]; norm_num1
  have hxL_hi30 : bin8.xLHi ≤ ((3526839008395184988422138222191 : ℝ) /
    1000000000000000000000000000000) := by
    dsimp only [bin8, LayerBinData.xLHi, LayerBinData.b0Lo, eps0Cert]; norm_num1
  have hcL := cLHi_bounds_of_factors bin8 ((2667557872771618599 : ℝ) /
    1000000000000000) ((2667557872771619349500552858930097 : ℝ) / 1000000000000000000000000000000)
    (by norm_num1) hCX_lo hCX_hi30 (by norm_num1) hxL_lo hxL_hi30 (by norm_num1) (by norm_num1)
  have hb0 : ((374211454607177 : ℝ) / 1000000000000000) ≤ bin8.b0Lo := by
    dsimp only [bin8, LayerBinData.b0Lo, eps0Cert]; norm_num1
  exact ⟨hcI, hcL.1, hcL.2, hCX_lo, hCX_hi15, hb0⟩

private lemma bin8_Hv_and_HT :
    bin8.Hv ≤ ((1173307911 : ℝ) / 100000) ∧
    bin8.HTHi ≤ ((4313767547 : ℝ) / 1000000) := by
  have hCL := bin8_cI_and_cL
  have hHv : bin8.Hv ≤ ((1173307911 : ℝ) / 100000) :=
    Hv_le_of_bounds bin8 ((795581749709859 : ℝ) / 250000000000) ((518528077729681 : ℝ) /
    500000000000) ((2239467012052373 : ℝ) / 1000000000000)
      (by dsimp only [bin8, LayerBinData.F0]; norm_num1)
      (by dsimp only [bin8, LayerBinData.CE, LayerBinData.k]; norm_num1)
      (by dsimp only [bin8, LayerBinData.Bv, LayerBinData.Tosc, sq1140Cert]; norm_num1)
      (by norm_num1)
  have hxT : bin8.xTHi ≤ ((4607159281080457 : ℝ) / 1000000000000000) :=
    xTHi_le_of_bounds bin8 ((374211454607177 : ℝ) / 1000000000000000) ((94898571354077 : ℝ) /
    200000000000000)
      (by dsimp only [bin8, LayerBinData.uh]; norm_num1) (by dsimp only [bin8]; norm_num1)
        (by dsimp only [bin8]; norm_num1)
      (by norm_num1) hCL.2.2.2.2.2 (by norm_num1)
      (by dsimp only [bin8, LayerBinData.CTsqHi, eps0Cert]; norm_num1)
      (by dsimp only [bin8, LayerBinData.uh]; norm_num1)
  have hHT : bin8.HTHi ≤ ((4313767547 : ℝ) / 1000000) :=
    HTHi_le_of_bounds bin8 ((45688236643 : ℝ) / 500000000000) ((414503946210037 : ℝ) / 500000000000)
      ((189089852586256573 : ℝ) / 250000000000000) ((4607159281080457 : ℝ) / 1000000000000000)
      (by dsimp only [bin8, LayerBinData.pHi, LayerBinData.k, LayerBinData.uh]; norm_num1)
      (by dsimp only [bin8, LayerBinData.BTHi, LayerBinData.k, sq32Cert]; norm_num1)
      (le_trans (by norm_num1) hCL.2.2.2.1) hCL.2.2.2.2.1
      (by norm_num1) hxT (by norm_num1)
  exact ⟨hHv, hHT⟩

theorem bin8_wall_and_delta_bounds :
    (59427191663 : ℝ) / 1000000000000 ≤ bin8.cILo ∧
    bin8.Hv ≤ (1173307911 : ℝ) / 100000 ∧
    bin8.HTHi ≤ (4313767547 : ℝ) / 1000000 ∧
    bin8.cLHi ≤ (2667557873 : ℝ) / 1000000 ∧
    binDeltaLoNat 8 ≤ bin8.exactDelta ∧
    bin8.exactPhiV ≤ (38583 : ℝ) / 7812500000 ∧
    bin8.exactCT ≤ (454639 : ℝ) / 250000000000 := by
  have hCL := bin8_cI_and_cL
  have hHT := bin8_Hv_and_HT
  have hcL_pos : 0 < bin8.cLHi := lt_of_lt_of_le (by norm_num1) hCL.2.1
  refine ⟨le_trans (by norm_num1) hCL.1, hHT.1, hHT.2, le_trans hCL.2.2.1 (by norm_num1), ?_, ?_,
    ?_⟩
  · exact exactDelta_ge_of_bounds bin8
      (by dsimp only [bin8]; norm_num1) (by dsimp only [bin8, LayerBinData.W0]; norm_num1)
      (by norm_num1) hCL.1 hcL_pos hCL.2.2.1
      (by simp only [bin8, binDeltaLoNat, LayerBinData.W0]; norm_num1)
  · exact exactPhiV_le_of_bounds bin8
      (by dsimp only [bin8]; norm_num1) (by dsimp only [bin8, LayerBinData.W2]; norm_num1)
      (by norm_num1) hHT.1 (by norm_num1) hCL.2.1
      (by dsimp only [bin8, LayerBinData.W2]; norm_num1)
  · exact exactCT_le_of_bounds bin8
      (by dsimp only [bin8]; norm_num1) (by dsimp only [bin8, LayerBinData.W0]; norm_num1)
      (by norm_num1) hHT.2 (by norm_num1) hCL.2.1
      (by dsimp only [bin8, LayerBinData.W0]; norm_num1)

end LiebOxford

end

end Papers.lieb_oxford_screening
