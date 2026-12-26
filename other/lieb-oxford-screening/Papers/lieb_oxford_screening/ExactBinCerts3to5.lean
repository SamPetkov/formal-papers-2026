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
# Exact Layer-Cake Bin Certificates (Bins 3 to 5)
-/

namespace Papers.lieb_oxford_screening

@[expose] public section

open Real MeasureTheory
open scoped BigOperators

namespace LiebOxford

/-- Layer-cake bin 3 on `[199/200, 249/250]` matching `lts/run.py` row 3. -/
noncomputable def bin3 : LayerBinData where
  zl := (199 : ℝ) / 200
  zh := (249 : ℝ) / 250
  wm := 1
  a := (99133 : ℝ) / 100000
  ell := (10947 : ℝ) / 10000
  t0 := (699 : ℝ) / 100000
  tauV := (61 : ℝ) / 10000
  tauT := (43 : ℝ) / 25000
  B := (11541 : ℝ) / 10000
  betaL := (197 : ℝ) / 500
  rEta := (171 : ℝ) / 5000
  theta := (2839 : ℝ) / 10000
  gammaF := (163 : ℝ) / 250
  D := (43811 : ℝ) / 31250
  cDip := (4331 : ℝ) / 100000
  cStar := (103763 : ℝ) / 1000
  Lb0 := (2181941 : ℝ) / 1000000
  Lb1 := (1671259 : ℝ) / 1000000
  Lb2 := (163097 : ℝ) / 125000
  Lb3 := (60443 : ℝ) / 62500
  Lb4 := (628129 : ℝ) / 1000000
  pStarHi := (16044319379 : ℝ) / 10000000
  logC0 := (13489 : ℝ) / 31250
  j1 := (841727 : ℝ) / 500000
  j0 := (1159833 : ℝ) / 1000000
  sqA0k := (130007327 : ℝ) / 100000000
  sqA2k := (26699677 : ℝ) / 50000000
  sqJ1 := (110003291 : ℝ) / 100000000

private lemma bin3_log_ladder :
    Real.log (1 / (1 - bin3.etaB (1 - bin3.t0))) ≤ bin3.Lb0 ∧
    Real.log (1 / (1 - bin3.etaB (95 / 100))) ≤ bin3.Lb1 ∧
    Real.log (1 / (1 - bin3.etaB (90 / 100))) ≤ bin3.Lb2 ∧
    Real.log (1 / (1 - bin3.etaB (83 / 100))) ≤ bin3.Lb3 ∧
    Real.log (1 / (1 - bin3.etaB (72 / 100))) ≤ bin3.Lb4 :=
  ⟨log_le_of_expTaylor5_sq6 ((10346806493 : ℝ) / 10000000000) ((535282023 : ℝ) / 500000000)
  ((2292214753 : ℝ) / 2000000000) ((205244081 : ℝ) / 156250000) ((4313613597 : ℝ) / 2500000000)
  ((14885809811 : ℝ) / 5000000000)
      (by dsimp only [bin3, LayerBinData.etaB]; norm_num1) (by dsimp only [bin3]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin3, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin3, LayerBinData.etaB]; norm_num1),
   log_le_of_expTaylor5_sq6 ((2566143411 : ℝ) / 2500000000) ((10536147209 : ℝ) / 10000000000)
   ((55505199 : ℝ) / 50000000) ((770206779 : ℝ) / 625000000) ((15186393149 : ℝ) / 10000000000)
   ((23062653687 : ℝ) / 10000000000)
      (by dsimp only [bin3, LayerBinData.etaB]; norm_num1) (by dsimp only [bin3]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin3, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin3, LayerBinData.etaB]; norm_num1),
   log_le_of_expTaylor5_sq6 ((5102981809 : ℝ) / 5000000000) ((10416169337 : ℝ) / 10000000000)
   ((2169931673 : ℝ) / 2000000000) ((11771508663 : ℝ) / 10000000000) ((692842081 : ℝ) / 500000000)
   ((1200075373 : ℝ) / 625000000)
      (by dsimp only [bin3, LayerBinData.etaB]; norm_num1) (by dsimp only [bin3]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin3, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin3, LayerBinData.etaB]; norm_num1),
   log_le_of_expTaylor5_sq6 ((5076127473 : ℝ) / 5000000000) ((644176753 : ℝ) / 625000000)
   ((10623070441 : ℝ) / 10000000000) ((11284962559 : ℝ) / 10000000000) ((2547007599 : ℝ) /
   2000000000) ((16218119273 : ℝ) / 10000000000)
      (by dsimp only [bin3, LayerBinData.etaB]; norm_num1) (by dsimp only [bin3]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin3, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin3, LayerBinData.etaB]; norm_num1),
   log_le_of_expTaylor5_sq6 ((10098628359 : ℝ) / 10000000000) ((10198229473 : ℝ) / 10000000000)
   ((5200194219 : ℝ) / 5000000000) ((5408403983 : ℝ) / 5000000000) ((11700333457 : ℝ) / 10000000000)
   ((136897803 : ℝ) / 100000000)
      (by dsimp only [bin3, LayerBinData.etaB]; norm_num1) (by dsimp only [bin3]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin3, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin3, LayerBinData.etaB]; norm_num1)⟩

private lemma bin3_ladder_P :
    (((3 / (4 * bin3.t0)) / 3) * ((6 / 5 : ℝ) / ((95 / 100 : ℝ) * bin3.rEta) +
      bin3.ladderC (1 - bin3.t0) bin3.Lb0) ≤ bin3.pStarHi) ∧
    (((3 / (4 * bin3.t0)) / 3) * ((6 / 5 : ℝ) / ((90 / 100 : ℝ) * bin3.rEta) +
      bin3.ladderC (95 / 100) bin3.Lb1) ≤ bin3.pStarHi) ∧
    (((3 * (bin3.dMin (90 / 100) - bin3.t0) / bin3.dMin (90 / 100) ^ 2) / 3) *
      ((6 / 5 : ℝ) / ((83 / 100 : ℝ) * bin3.rEta) + bin3.ladderC (90 / 100) bin3.Lb2) ≤
      bin3.pStarHi) ∧
    (((3 * (bin3.dMin (83 / 100) - bin3.t0) / bin3.dMin (83 / 100) ^ 2) / 3) *
      ((6 / 5 : ℝ) / ((72 / 100 : ℝ) * bin3.rEta) + bin3.ladderC (83 / 100) bin3.Lb3) ≤
      bin3.pStarHi) ∧
    (((3 * (bin3.dMin (72 / 100) - bin3.t0) / bin3.dMin (72 / 100) ^ 2) / 3) *
      ((6 / 5 : ℝ) / (bin3.mMin * bin3.rEta) + bin3.ladderC (72 / 100) bin3.Lb4) ≤
        bin3.pStarHi) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold LayerBinData.ladderC
    exact ladder_level_bound
      (by
        dsimp only [bin3]; norm_num1)
      (by
        dsimp only [bin3]; norm_num1)
      (by
        dsimp only [bin3, LayerBinData.etaB]; norm_num1)
  · unfold LayerBinData.ladderC
    exact ladder_level_bound
      (by
        dsimp only [bin3]; norm_num1)
      (by
        dsimp only [bin3]; norm_num1)
      (by
        dsimp only [bin3, LayerBinData.etaB]; norm_num1)
  · unfold LayerBinData.ladderC
    exact ladder_level_bound
      (by
        dsimp only [bin3, LayerBinData.dMin]; norm_num1)
      (by
        dsimp only [bin3, LayerBinData.dMin]; norm_num1)
      (by
        dsimp only [bin3, LayerBinData.dMin, LayerBinData.etaB]; norm_num1)
  · unfold LayerBinData.ladderC
    exact ladder_level_bound
      (by
        dsimp only [bin3, LayerBinData.dMin]; norm_num1)
      (by
        dsimp only [bin3, LayerBinData.dMin]; norm_num1)
      (by
        dsimp only [bin3, LayerBinData.dMin, LayerBinData.etaB]; norm_num1)
  · unfold LayerBinData.ladderC
    exact ladder_level_bound
      (by
        dsimp only [bin3, LayerBinData.dMin]; norm_num1)
      (by
        dsimp only [bin3, LayerBinData.dMin, LayerBinData.mMin]; norm_num1)
      (by
        dsimp only [bin3, LayerBinData.dMin, LayerBinData.mMin, LayerBinData.etaB]; norm_num1)

private lemma bin3_log_transport :
    Real.log bin3.c0m ≤ bin3.logC0 ∧
    Real.log (bin3.c0m / bin3.b0m) ≤ bin3.j1 ∧
    Real.log (1 + 2 * bin3.ell) ≤ bin3.j0 :=
  ⟨log_le_of_expTaylor5_sq6 ((10067672953 : ℝ) / 10000000000) ((2533950967 : ℝ) / 2500000000)
  ((2054690401 : ℝ) / 2000000000) ((10554381609 : ℝ) / 10000000000) ((5569748557 : ℝ) / 5000000000)
  ((2481767919 : ℝ) / 2000000000)
      (by dsimp only [bin3, LayerBinData.c0m, LayerBinData.rLow]; norm_num1)
        (by dsimp only [bin3]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin3, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin3, LayerBinData.c0m, LayerBinData.rLow]; norm_num1),
   log_le_of_expTaylor5_sq6 ((10266529713 : ℝ) / 10000000000) ((5270081617 : ℝ) / 5000000000)
   ((11109504099 : ℝ) / 10000000000) ((3085527033 : ℝ) / 2500000000) ((7616381657 : ℝ) / 5000000000)
   ((11601853909 : ℝ) / 5000000000)
      (by dsimp only [bin3, LayerBinData.c0m, LayerBinData.rLow,
        LayerBinData.b0m]; norm_num1) (by dsimp only [bin3]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin3, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin3, LayerBinData.c0m, LayerBinData.rLow, LayerBinData.b0m]; norm_num1),
   log_le_of_expTaylor5_sq6 ((1272859497 : ℝ) / 1250000000) ((5184548157 : ℝ) / 5000000000)
   ((2687953959 : ℝ) / 2500000000) ((11560154377 : ℝ) / 10000000000) ((6681858461 : ℝ) / 5000000000)
   ((17858892997 : ℝ) / 10000000000)
      (by dsimp only [bin3]; norm_num1) (by dsimp only [bin3]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin3, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin3]; norm_num1)⟩

private lemma bin3_envelopes_and_sqrts :
    A0New bin3.D bin3.b0m bin3.c0m ≤ bin3.A0Hi ∧
    A2New bin3.D bin3.b2m ≤ bin3.A2Hi ∧
    Real.sqrt (bin3.A0Hi / bin3.k) ≤ bin3.sqA0k ∧
    Real.sqrt (bin3.A2Hi / bin3.k) ≤ bin3.sqA2k ∧
    Real.sqrt ((1 + 3 * bin3.j1) / 5) ≤ bin3.sqJ1 := by
  have hD_pos : 0 < bin3.D := by dsimp only [bin3]; norm_num1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold LayerBinData.A0Hi
    exact A0New_le_rational_bound hD_pos
      (by dsimp only [bin3, LayerBinData.b0m]; norm_num1)
      (by dsimp only [bin3, LayerBinData.b0m]; norm_num1)
      (by dsimp only [bin3, LayerBinData.c0m, LayerBinData.rLow]; norm_num1)
      s3LoCert_pos s3LoCert_le_sqrt3 M0Const_le_M0HiCert bin3_log_transport.1
  · unfold LayerBinData.A2Hi
    exact A2New_le_rational_bound hD_pos
      (by dsimp only [bin3, LayerBinData.b2m]; norm_num1)
      (by dsimp only [bin3, LayerBinData.b2m]; norm_num1)
      s3LoCert_pos s3LoCert_le_sqrt3
  · rw [A0Hi_div_k_eq bin3 hD_pos.ne']
    exact sqrt_le_of_le_sq (by dsimp only [bin3]; norm_num1)
      (by dsimp only [bin3, LayerBinData.b0m, s3LoCert, M0HiCert]; norm_num1)
  · rw [A2Hi_div_k_eq bin3 hD_pos.ne']
    exact sqrt_le_of_le_sq (by dsimp only [bin3]; norm_num1)
      (by dsimp only [bin3, LayerBinData.b2m, s3LoCert]; norm_num1)
  · exact sqrt_le_of_le_sq (by dsimp only [bin3]; norm_num1) (by dsimp only [bin3]; norm_num1)

theorem bin3_valid : BinCertificateValid bin3 := by
  have hz : 0 < bin3.zl ∧ bin3.zl < bin3.zh ∧ bin3.zh ≤ 1 :=
    ⟨by dsimp only [bin3]; norm_num1,
    by dsimp only [bin3]; norm_num1,
    by dsimp only [bin3]; norm_num1⟩
  have hgeom : 0 < bin3.a ∧ bin3.a < 1 ∧ 1 < bin3.ell ∧ bin3.ell < bin3.D ∧ bin3.ell < bin3.B ∧
    bin3.D ^ 2 ≤ 2 * bin3.a ^ 2 :=
    ⟨by dsimp only [bin3]; norm_num1,
      by dsimp only [bin3]; norm_num1,
      by dsimp only [bin3]; norm_num1,
      by dsimp only [bin3]; norm_num1,
      by dsimp only [bin3]; norm_num1,
      by dsimp only [bin3]; norm_num1⟩
  have hpos : 0 < bin3.t0 ∧ bin3.t0 < (1 : ℝ) / 3 ∧ 0 < bin3.tauV ∧ 0 < bin3.tauT ∧ 0 < bin3.betaL ∧
      0 < bin3.rEta ∧ 0 < bin3.theta ∧ bin3.theta < 1 ∧ 0 < bin3.gammaF :=
    ⟨by dsimp only [bin3]; norm_num1,
      by dsimp only [bin3]; norm_num1,
      by dsimp only [bin3]; norm_num1,
      by dsimp only [bin3]; norm_num1,
      by dsimp only [bin3]; norm_num1,
      by dsimp only [bin3]; norm_num1,
      by dsimp only [bin3]; norm_num1,
      by dsimp only [bin3]; norm_num1,
      by dsimp only [bin3]; norm_num1⟩
  have hpLo : 0 < bin3.pLo := by
    dsimp only [bin3, LayerBinData.pLo, LayerBinData.k, LayerBinData.ul]; norm_num1
  have hb0Lo : 0 < bin3.b0Lo := by dsimp only [bin3, LayerBinData.b0Lo, eps0Cert]; norm_num1
  have hP := bin3_ladder_P
  have hE := bin3_envelopes_and_sqrts
  exact {
    z_range := hz
    w_range := ⟨by dsimp only [bin3]; norm_num1, by dsimp only [bin3]; norm_num1⟩
    geom := hgeom
    pos_params := hpos
    pLo_pos := hpLo
    dip_valid := ⟨by dsimp only [bin3]; norm_num1,
      by dsimp only [bin3]; norm_num1,
      by dsimp only [bin3]; norm_num1,
      by dsimp only [bin3, LayerBinData.etaV]; norm_num1⟩
    rLow_pos := by dsimp only [bin3, LayerBinData.rLow]; norm_num1
    ladder_cuts := ⟨by dsimp only [bin3, LayerBinData.mMin]; norm_num1,
      by norm_num1,
      by norm_num1,
      by norm_num1,
      by dsimp only [bin3]; norm_num1⟩
    eta_lt_one := ⟨by dsimp only [bin3, LayerBinData.etaB]; norm_num1,
      by dsimp only [bin3, LayerBinData.etaB]; norm_num1,
      by dsimp only [bin3, LayerBinData.etaB]; norm_num1,
      by dsimp only [bin3, LayerBinData.etaB]; norm_num1,
      by dsimp only [bin3, LayerBinData.etaB]; norm_num1⟩
    log_ladder := bin3_log_ladder
    ladder_dMin := ⟨by dsimp only [bin3, LayerBinData.dMin]; norm_num1,
      by dsimp only [bin3, LayerBinData.dMin]; norm_num1,
      by dsimp only [bin3, LayerBinData.dMin]; norm_num1⟩
    P0_le := hP.1
    P1_le := hP.2.1
    P2_le := hP.2.2.1
    P3_le := hP.2.2.2.1
    P4_le := hP.2.2.2.2
    transport_domain := ⟨by dsimp only [bin3, LayerBinData.b0m]; norm_num1,
      by dsimp only [bin3, LayerBinData.b0m]; norm_num1,
      by dsimp only [bin3, LayerBinData.c0m, LayerBinData.rLow]; norm_num1⟩
    log_transport := bin3_log_transport
    A0_bound := hE.1
    A2_bound := hE.2.1
    sqrt_bounds := ⟨hE.2.2.1, hE.2.2.2.1, hE.2.2.2.2⟩
    b0Lo_pos := hb0Lo
    walls_pos := walls_pos_of_basic bin3 hz.1 hz.2.1 (lt_trans
      (lt_trans zero_lt_one hgeom.2.2.1) hgeom.2.2.2.1)
      hgeom.2.2.1 (lt_trans (lt_trans zero_lt_one hgeom.2.2.1) hgeom.2.2.2.2.1)
      hpos.2.2.1 hpos.2.2.2.1 hpos.2.2.2.2.1 hpos.2.2.2.2.2.2.1 hpos.2.2.2.2.2.2.2.1
      hpLo (by dsimp only [bin3]; norm_num1) (by dsimp only [bin3]; norm_num1)
        (by dsimp only [bin3]; norm_num1) hb0Lo
  }

private lemma bin3_cI_and_cL :
    ((12749059814112465203257963649 : ℝ) / 250000000000000000000000000000) ≤ bin3.cILo ∧
    ((1178113029578909 : ℝ) / 400000000000) ≤ bin3.cLHi ∧
    bin3.cLHi ≤ ((2945282573947272897829832901851307 : ℝ) / 1000000000000000000000000000000) ∧
    ((391436598457768163 : ℝ) / 500000000000000) ≤ bin3.CXHi ∧
    bin3.CXHi ≤ ((782873196915536327 : ℝ) / 1000000000000000) ∧
    ((2899885251693 : ℝ) / 7812500000000) ≤ bin3.b0Lo := by
  have hcI : ((12749059814112465203257963649 : ℝ) / 250000000000000000000000000000) ≤ bin3.cILo :=
    cILo_ge_of_bounds bin3 ((50185182025333069825148192213 : ℝ) /
      1000000000000000000000000000000) (by dsimp only [bin3]; norm_num1)
      (by dsimp only [bin3, LayerBinData.pLo, LayerBinData.k, LayerBinData.ul]; norm_num1)
      (by dsimp only [bin3]; norm_num1)
  have hCX_lo : ((391436598457768163 : ℝ) / 500000000000000) ≤ bin3.CXHi := by
    dsimp only [bin3, LayerBinData.CXHi, LayerBinData.k, LayerBinData.ul]; norm_num1
  have hCX_hi30 : bin3.CXHi ≤ ((782873196915536326919236154252443 : ℝ) /
    1000000000000000000000000000000) := by
    dsimp only [bin3, LayerBinData.CXHi, LayerBinData.k, LayerBinData.ul]; norm_num1
  have hCX_hi15 : bin3.CXHi ≤ ((782873196915536327 : ℝ) /
    1000000000000000) := le_trans hCX_hi30 (by norm_num1)
  have hxL_lo : ((940536278911921 : ℝ) / 250000000000000) ≤ bin3.xLHi := by
    dsimp only [bin3, LayerBinData.xLHi, LayerBinData.b0Lo, eps0Cert]; norm_num1
  have hxL_hi30 : bin3.xLHi ≤ ((3762145115647684503573943938163 : ℝ) /
    1000000000000000000000000000000) := by
    dsimp only [bin3, LayerBinData.xLHi, LayerBinData.b0Lo, eps0Cert]; norm_num1
  have hcL := cLHi_bounds_of_factors bin3 ((1178113029578909 : ℝ) /
    400000000000) ((2945282573947272897829832901851307 : ℝ) / 1000000000000000000000000000000)
    (by norm_num1) hCX_lo hCX_hi30 (by norm_num1) hxL_lo hxL_hi30 (by norm_num1) (by norm_num1)
  have hb0 : ((2899885251693 : ℝ) / 7812500000000) ≤ bin3.b0Lo := by
    dsimp only [bin3, LayerBinData.b0Lo, eps0Cert]; norm_num1
  exact ⟨hcI, hcL.1, hcL.2, hCX_lo, hCX_hi15, hb0⟩

private lemma bin3_Hv_and_HT :
    bin3.Hv ≤ ((766100923 : ℝ) / 62500) ∧
    bin3.HTHi ≤ ((2060706007 : ℝ) / 500000) := by
  have hCL := bin3_cI_and_cL
  have hHv : bin3.Hv ≤ ((766100923 : ℝ) / 62500) :=
    Hv_le_of_bounds bin3 ((3391207153931539 : ℝ) / 1000000000000) ((246372544419247 : ℝ) /
    250000000000) ((2410045771868399 : ℝ) / 1000000000000)
      (by dsimp only [bin3, LayerBinData.F0]; norm_num1)
      (by dsimp only [bin3, LayerBinData.CE, LayerBinData.k]; norm_num1)
      (by dsimp only [bin3, LayerBinData.Bv, LayerBinData.Tosc, sq1140Cert]; norm_num1)
      (by norm_num1)
  have hxT : bin3.xTHi ≤ ((2085526892644323 : ℝ) / 500000000000000) :=
    xTHi_le_of_bounds bin3 ((2899885251693 : ℝ) / 7812500000000) ((236493060967363 : ℝ) /
    500000000000000)
      (by dsimp only [bin3, LayerBinData.uh]; norm_num1) (by dsimp only [bin3]; norm_num1)
        (by dsimp only [bin3]; norm_num1)
      (by norm_num1) hCL.2.2.2.2.2 (by norm_num1)
      (by dsimp only [bin3, LayerBinData.CTsqHi, eps0Cert]; norm_num1)
      (by dsimp only [bin3, LayerBinData.uh]; norm_num1)
  have hHT : bin3.HTHi ≤ ((2060706007 : ℝ) / 500000) :=
    HTHi_le_of_bounds bin3 ((81043609291 : ℝ) / 1000000000000) ((855924758113921 : ℝ) /
    1000000000000)
      ((782873196915536327 : ℝ) / 1000000000000000) ((2085526892644323 : ℝ) / 500000000000000)
      (by dsimp only [bin3, LayerBinData.pHi, LayerBinData.k, LayerBinData.uh]; norm_num1)
      (by dsimp only [bin3, LayerBinData.BTHi, LayerBinData.k, sq32Cert]; norm_num1)
      (le_trans (by norm_num1) hCL.2.2.2.1) hCL.2.2.2.2.1
      (by norm_num1) hxT (by norm_num1)
  exact ⟨hHv, hHT⟩

theorem bin3_wall_and_delta_bounds :
    (6374529907 : ℝ) / 125000000000 ≤ bin3.cILo ∧
    bin3.Hv ≤ (766100923 : ℝ) / 62500 ∧
    bin3.HTHi ≤ (2060706007 : ℝ) / 500000 ∧
    bin3.cLHi ≤ (1472641287 : ℝ) / 500000 ∧
    binDeltaLoNat 3 ≤ bin3.exactDelta ∧
    bin3.exactPhiV ≤ (11110329 : ℝ) / 200000000000 ∧
    bin3.exactCT ≤ (18848229 : ℝ) / 1000000000000 := by
  have hCL := bin3_cI_and_cL
  have hHT := bin3_Hv_and_HT
  have hcL_pos : 0 < bin3.cLHi := lt_of_lt_of_le (by norm_num1) hCL.2.1
  refine ⟨le_trans (by norm_num1) hCL.1, hHT.1, hHT.2, le_trans hCL.2.2.1 (by norm_num1), ?_, ?_,
    ?_⟩
  · exact exactDelta_ge_of_bounds bin3
      (by dsimp only [bin3]; norm_num1) (by dsimp only [bin3, LayerBinData.W0]; norm_num1)
      (by norm_num1) hCL.1 hcL_pos hCL.2.2.1
      (by simp only [bin3, binDeltaLoNat, LayerBinData.W0]; norm_num1)
  · exact exactPhiV_le_of_bounds bin3
      (by dsimp only [bin3]; norm_num1) (by dsimp only [bin3, LayerBinData.W2]; norm_num1)
      (by norm_num1) hHT.1 (by norm_num1) hCL.2.1
      (by dsimp only [bin3, LayerBinData.W2]; norm_num1)
  · exact exactCT_le_of_bounds bin3
      (by dsimp only [bin3]; norm_num1) (by dsimp only [bin3, LayerBinData.W0]; norm_num1)
      (by norm_num1) hHT.2 (by norm_num1) hCL.2.1
      (by dsimp only [bin3, LayerBinData.W0]; norm_num1)

/-- Layer-cake bin 4 on `[249/250, 997/1000]` matching `lts/run.py` row 4. -/
noncomputable def bin4 : LayerBinData where
  zl := (249 : ℝ) / 250
  zh := (997 : ℝ) / 1000
  wm := 1
  a := (24781 : ℝ) / 25000
  ell := (10947 : ℝ) / 10000
  t0 := (711 : ℝ) / 100000
  tauV := (83 : ℝ) / 12500
  tauT := (87 : ℝ) / 50000
  B := (1437 : ℝ) / 1250
  betaL := (191 : ℝ) / 500
  rEta := (3463 : ℝ) / 100000
  theta := (2599 : ℝ) / 10000
  gammaF := (13 : ℝ) / 20
  D := (56073 : ℝ) / 40000
  cDip := (2193 : ℝ) / 50000
  cStar := (103529 : ℝ) / 1000
  Lb0 := (2243569 : ℝ) / 1000000
  Lb1 := (426431 : ℝ) / 250000
  Lb2 := (1326077 : ℝ) / 1000000
  Lb3 := (979959 : ℝ) / 1000000
  Lb4 := (635009 : ℝ) / 1000000
  pStarHi := (79088967519 : ℝ) / 50000000
  logC0 := (4323 : ℝ) / 10000
  j1 := (168407 : ℝ) / 100000
  j0 := (1159833 : ℝ) / 1000000
  sqA0k := (130042263 : ℝ) / 100000000
  sqA2k := (26697257 : ℝ) / 50000000
  sqJ1 := (11002009 : ℝ) / 10000000

private lemma bin4_log_ladder :
    Real.log (1 / (1 - bin4.etaB (1 - bin4.t0))) ≤ bin4.Lb0 ∧
    Real.log (1 / (1 - bin4.etaB (95 / 100))) ≤ bin4.Lb1 ∧
    Real.log (1 / (1 - bin4.etaB (90 / 100))) ≤ bin4.Lb2 ∧
    Real.log (1 / (1 - bin4.etaB (83 / 100))) ≤ bin4.Lb3 ∧
    Real.log (1 / (1 - bin4.etaB (72 / 100))) ≤ bin4.Lb4 :=
  ⟨log_le_of_expTaylor5_sq6 ((10356774619 : ℝ) / 10000000000) ((214525561 : ℝ) / 200000000)
  ((143816301 : ℝ) / 125000000) ((13237202197 : ℝ) / 10000000000) ((87611761 : ℝ) / 50000000)
  ((15351641331 : ℝ) / 5000000000)
      (by dsimp only [bin4, LayerBinData.etaB]; norm_num1) (by dsimp only [bin4]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin4, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin4, LayerBinData.etaB]; norm_num1),
   log_le_of_expTaylor5_sq6 ((5135051383 : ℝ) / 5000000000) ((5273750541 : ℝ) / 5000000000)
   ((11124977907 : ℝ) / 10000000000) ((12376513343 : ℝ) / 10000000000) ((3829452063 : ℝ) /
   2500000000) ((5865881241 : ℝ) / 2500000000)
      (by dsimp only [bin4, LayerBinData.etaB]; norm_num1) (by dsimp only [bin4]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin4, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin4, LayerBinData.etaB]; norm_num1),
   log_le_of_expTaylor5_sq6 ((1276170127 : ℝ) / 1250000000) ((2084621047 : ℝ) / 2000000000)
   ((10864112273 : ℝ) / 10000000000) ((2950723387 : ℝ) / 2500000000) ((1393082961 : ℝ) / 1000000000)
   ((9703400681 : ℝ) / 5000000000)
      (by dsimp only [bin4, LayerBinData.etaB]; norm_num1) (by dsimp only [bin4]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin4, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin4, LayerBinData.etaB]; norm_num1),
   log_le_of_expTaylor5_sq6 ((2030859373 : ℝ) / 2000000000) ((5155487241 : ℝ) / 5000000000)
   ((2657904869 : ℝ) / 2500000000) ((2825783317 : ℝ) / 2500000000) ((12776082167 : ℝ) / 10000000000)
   ((16322827553 : ℝ) / 10000000000)
      (by dsimp only [bin4, LayerBinData.etaB]; norm_num1) (by dsimp only [bin4]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin4, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin4, LayerBinData.etaB]; norm_num1),
   log_le_of_expTaylor5_sq6 ((504985701 : ℝ) / 500000000) ((1275052791 : ℝ) / 1250000000)
   ((5202430783 : ℝ) / 5000000000) ((541305721 : ℝ) / 500000000) ((11720475343 : ℝ) / 10000000000)
   ((6868477113 : ℝ) / 5000000000)
      (by dsimp only [bin4, LayerBinData.etaB]; norm_num1) (by dsimp only [bin4]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin4, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin4, LayerBinData.etaB]; norm_num1)⟩

private lemma bin4_ladder_P :
    (((3 / (4 * bin4.t0)) / 3) * ((6 / 5 : ℝ) / ((95 / 100 : ℝ) * bin4.rEta) +
      bin4.ladderC (1 - bin4.t0) bin4.Lb0) ≤ bin4.pStarHi) ∧
    (((3 / (4 * bin4.t0)) / 3) * ((6 / 5 : ℝ) / ((90 / 100 : ℝ) * bin4.rEta) +
      bin4.ladderC (95 / 100) bin4.Lb1) ≤ bin4.pStarHi) ∧
    (((3 * (bin4.dMin (90 / 100) - bin4.t0) / bin4.dMin (90 / 100) ^ 2) / 3) *
      ((6 / 5 : ℝ) / ((83 / 100 : ℝ) * bin4.rEta) + bin4.ladderC (90 / 100) bin4.Lb2) ≤
      bin4.pStarHi) ∧
    (((3 * (bin4.dMin (83 / 100) - bin4.t0) / bin4.dMin (83 / 100) ^ 2) / 3) *
      ((6 / 5 : ℝ) / ((72 / 100 : ℝ) * bin4.rEta) + bin4.ladderC (83 / 100) bin4.Lb3) ≤
      bin4.pStarHi) ∧
    (((3 * (bin4.dMin (72 / 100) - bin4.t0) / bin4.dMin (72 / 100) ^ 2) / 3) *
      ((6 / 5 : ℝ) / (bin4.mMin * bin4.rEta) + bin4.ladderC (72 / 100) bin4.Lb4) ≤
        bin4.pStarHi) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold LayerBinData.ladderC
    exact ladder_level_bound
      (by
        dsimp only [bin4]; norm_num1)
      (by
        dsimp only [bin4]; norm_num1)
      (by
        dsimp only [bin4, LayerBinData.etaB]; norm_num1)
  · unfold LayerBinData.ladderC
    exact ladder_level_bound
      (by
        dsimp only [bin4]; norm_num1)
      (by
        dsimp only [bin4]; norm_num1)
      (by
        dsimp only [bin4, LayerBinData.etaB]; norm_num1)
  · unfold LayerBinData.ladderC
    exact ladder_level_bound
      (by
        dsimp only [bin4, LayerBinData.dMin]; norm_num1)
      (by
        dsimp only [bin4, LayerBinData.dMin]; norm_num1)
      (by
        dsimp only [bin4, LayerBinData.dMin, LayerBinData.etaB]; norm_num1)
  · unfold LayerBinData.ladderC
    exact ladder_level_bound
      (by
        dsimp only [bin4, LayerBinData.dMin]; norm_num1)
      (by
        dsimp only [bin4, LayerBinData.dMin]; norm_num1)
      (by
        dsimp only [bin4, LayerBinData.dMin, LayerBinData.etaB]; norm_num1)
  · unfold LayerBinData.ladderC
    exact ladder_level_bound
      (by
        dsimp only [bin4, LayerBinData.dMin]; norm_num1)
      (by
        dsimp only [bin4, LayerBinData.dMin, LayerBinData.mMin]; norm_num1)
      (by
        dsimp only [bin4, LayerBinData.dMin, LayerBinData.mMin, LayerBinData.etaB]; norm_num1)

private lemma bin4_log_transport :
    Real.log bin4.c0m ≤ bin4.logC0 ∧
    Real.log (bin4.c0m / bin4.b0m) ≤ bin4.j1 ∧
    Real.log (1 + 2 * bin4.ell) ≤ bin4.j0 :=
  ⟨log_le_of_expTaylor5_sq6 ((5033887759 : ℝ) / 5000000000) ((2534002597 : ℝ) / 2500000000)
  ((5136935329 : ℝ) / 5000000000) ((10555241829 : ℝ) / 10000000000) ((5570656503 : ℝ) / 5000000000)
  ((12412885549 : ℝ) / 10000000000)
      (by dsimp only [bin4, LayerBinData.c0m, LayerBinData.rLow]; norm_num1)
        (by dsimp only [bin4]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin4, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin4, LayerBinData.c0m, LayerBinData.rLow]; norm_num1),
   log_le_of_expTaylor5_sq6 ((10266628529 : ℝ) / 10000000000) ((2108073227 : ℝ) / 2000000000)
   ((444397273 : ℝ) / 400000000) ((2468611703 : ℝ) / 2000000000) ((304702187 : ℝ) / 200000000)
   ((2321085569 : ℝ) / 1000000000)
      (by dsimp only [bin4, LayerBinData.c0m, LayerBinData.rLow,
        LayerBinData.b0m]; norm_num1) (by dsimp only [bin4]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin4, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin4, LayerBinData.c0m, LayerBinData.rLow, LayerBinData.b0m]; norm_num1),
   log_le_of_expTaylor5_sq6 ((1272859497 : ℝ) / 1250000000) ((5184548157 : ℝ) / 5000000000)
   ((2687953959 : ℝ) / 2500000000) ((11560154377 : ℝ) / 10000000000) ((6681858461 : ℝ) / 5000000000)
   ((17858892997 : ℝ) / 10000000000)
      (by dsimp only [bin4]; norm_num1) (by dsimp only [bin4]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin4, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin4]; norm_num1)⟩

private lemma bin4_envelopes_and_sqrts :
    A0New bin4.D bin4.b0m bin4.c0m ≤ bin4.A0Hi ∧
    A2New bin4.D bin4.b2m ≤ bin4.A2Hi ∧
    Real.sqrt (bin4.A0Hi / bin4.k) ≤ bin4.sqA0k ∧
    Real.sqrt (bin4.A2Hi / bin4.k) ≤ bin4.sqA2k ∧
    Real.sqrt ((1 + 3 * bin4.j1) / 5) ≤ bin4.sqJ1 := by
  have hD_pos : 0 < bin4.D := by dsimp only [bin4]; norm_num1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold LayerBinData.A0Hi
    exact A0New_le_rational_bound hD_pos
      (by dsimp only [bin4, LayerBinData.b0m]; norm_num1)
      (by dsimp only [bin4, LayerBinData.b0m]; norm_num1)
      (by dsimp only [bin4, LayerBinData.c0m, LayerBinData.rLow]; norm_num1)
      s3LoCert_pos s3LoCert_le_sqrt3 M0Const_le_M0HiCert bin4_log_transport.1
  · unfold LayerBinData.A2Hi
    exact A2New_le_rational_bound hD_pos
      (by dsimp only [bin4, LayerBinData.b2m]; norm_num1)
      (by dsimp only [bin4, LayerBinData.b2m]; norm_num1)
      s3LoCert_pos s3LoCert_le_sqrt3
  · rw [A0Hi_div_k_eq bin4 hD_pos.ne']
    exact sqrt_le_of_le_sq (by dsimp only [bin4]; norm_num1)
      (by dsimp only [bin4, LayerBinData.b0m, s3LoCert, M0HiCert]; norm_num1)
  · rw [A2Hi_div_k_eq bin4 hD_pos.ne']
    exact sqrt_le_of_le_sq (by dsimp only [bin4]; norm_num1)
      (by dsimp only [bin4, LayerBinData.b2m, s3LoCert]; norm_num1)
  · exact sqrt_le_of_le_sq (by dsimp only [bin4]; norm_num1) (by dsimp only [bin4]; norm_num1)

theorem bin4_valid : BinCertificateValid bin4 := by
  have hz : 0 < bin4.zl ∧ bin4.zl < bin4.zh ∧ bin4.zh ≤ 1 :=
    ⟨by dsimp only [bin4]; norm_num1,
    by dsimp only [bin4]; norm_num1,
    by dsimp only [bin4]; norm_num1⟩
  have hgeom : 0 < bin4.a ∧ bin4.a < 1 ∧ 1 < bin4.ell ∧ bin4.ell < bin4.D ∧ bin4.ell < bin4.B ∧
    bin4.D ^ 2 ≤ 2 * bin4.a ^ 2 :=
    ⟨by dsimp only [bin4]; norm_num1,
      by dsimp only [bin4]; norm_num1,
      by dsimp only [bin4]; norm_num1,
      by dsimp only [bin4]; norm_num1,
      by dsimp only [bin4]; norm_num1,
      by dsimp only [bin4]; norm_num1⟩
  have hpos : 0 < bin4.t0 ∧ bin4.t0 < (1 : ℝ) / 3 ∧ 0 < bin4.tauV ∧ 0 < bin4.tauT ∧ 0 < bin4.betaL ∧
      0 < bin4.rEta ∧ 0 < bin4.theta ∧ bin4.theta < 1 ∧ 0 < bin4.gammaF :=
    ⟨by dsimp only [bin4]; norm_num1,
      by dsimp only [bin4]; norm_num1,
      by dsimp only [bin4]; norm_num1,
      by dsimp only [bin4]; norm_num1,
      by dsimp only [bin4]; norm_num1,
      by dsimp only [bin4]; norm_num1,
      by dsimp only [bin4]; norm_num1,
      by dsimp only [bin4]; norm_num1,
      by dsimp only [bin4]; norm_num1⟩
  have hpLo : 0 < bin4.pLo := by
    dsimp only [bin4, LayerBinData.pLo, LayerBinData.k, LayerBinData.ul]; norm_num1
  have hb0Lo : 0 < bin4.b0Lo := by dsimp only [bin4, LayerBinData.b0Lo, eps0Cert]; norm_num1
  have hP := bin4_ladder_P
  have hE := bin4_envelopes_and_sqrts
  exact {
    z_range := hz
    w_range := ⟨by dsimp only [bin4]; norm_num1, by dsimp only [bin4]; norm_num1⟩
    geom := hgeom
    pos_params := hpos
    pLo_pos := hpLo
    dip_valid := ⟨by dsimp only [bin4]; norm_num1,
      by dsimp only [bin4]; norm_num1,
      by dsimp only [bin4]; norm_num1,
      by dsimp only [bin4, LayerBinData.etaV]; norm_num1⟩
    rLow_pos := by dsimp only [bin4, LayerBinData.rLow]; norm_num1
    ladder_cuts := ⟨by dsimp only [bin4, LayerBinData.mMin]; norm_num1,
      by norm_num1,
      by norm_num1,
      by norm_num1,
      by dsimp only [bin4]; norm_num1⟩
    eta_lt_one := ⟨by dsimp only [bin4, LayerBinData.etaB]; norm_num1,
      by dsimp only [bin4, LayerBinData.etaB]; norm_num1,
      by dsimp only [bin4, LayerBinData.etaB]; norm_num1,
      by dsimp only [bin4, LayerBinData.etaB]; norm_num1,
      by dsimp only [bin4, LayerBinData.etaB]; norm_num1⟩
    log_ladder := bin4_log_ladder
    ladder_dMin := ⟨by dsimp only [bin4, LayerBinData.dMin]; norm_num1,
      by dsimp only [bin4, LayerBinData.dMin]; norm_num1,
      by dsimp only [bin4, LayerBinData.dMin]; norm_num1⟩
    P0_le := hP.1
    P1_le := hP.2.1
    P2_le := hP.2.2.1
    P3_le := hP.2.2.2.1
    P4_le := hP.2.2.2.2
    transport_domain := ⟨by dsimp only [bin4, LayerBinData.b0m]; norm_num1,
      by dsimp only [bin4, LayerBinData.b0m]; norm_num1,
      by dsimp only [bin4, LayerBinData.c0m, LayerBinData.rLow]; norm_num1⟩
    log_transport := bin4_log_transport
    A0_bound := hE.1
    A2_bound := hE.2.1
    sqrt_bounds := ⟨hE.2.2.1, hE.2.2.2.1, hE.2.2.2.2⟩
    b0Lo_pos := hb0Lo
    walls_pos := walls_pos_of_basic bin4 hz.1 hz.2.1 (lt_trans
      (lt_trans zero_lt_one hgeom.2.2.1) hgeom.2.2.2.1)
      hgeom.2.2.1 (lt_trans (lt_trans zero_lt_one hgeom.2.2.1) hgeom.2.2.2.2.1)
      hpos.2.2.1 hpos.2.2.2.1 hpos.2.2.2.2.1 hpos.2.2.2.2.2.2.1 hpos.2.2.2.2.2.2.2.1
      hpLo (by dsimp only [bin4]; norm_num1) (by dsimp only [bin4]; norm_num1)
        (by dsimp only [bin4]; norm_num1) hb0Lo
  }

private lemma bin4_cI_and_cL :
    ((52413108038730635056387876547 : ℝ) / 1000000000000000000000000000000) ≤ bin4.cILo ∧
    ((112216368459863649 : ℝ) / 40000000000000) ≤ bin4.cLHi ∧
    bin4.cLHi ≤ ((2805409211496591863189383558519487 : ℝ) / 1000000000000000000000000000000) ∧
    ((386131698591538511 : ℝ) / 500000000000000) ≤ bin4.CXHi ∧
    bin4.CXHi ≤ ((772263397183077023 : ℝ) / 1000000000000000) ∧
    ((371945088525627 : ℝ) / 1000000000000000) ≤ bin4.b0Lo := by
  have hcI : ((52413108038730635056387876547 : ℝ) / 1000000000000000000000000000000) ≤ bin4.cILo :=
    cILo_ge_of_bounds bin4 ((12946743848432438114558215581 : ℝ) /
      250000000000000000000000000000) (by dsimp only [bin4]; norm_num1)
      (by dsimp only [bin4, LayerBinData.pLo, LayerBinData.k, LayerBinData.ul]; norm_num1)
      (by dsimp only [bin4]; norm_num1)
  have hCX_lo : ((386131698591538511 : ℝ) / 500000000000000) ≤ bin4.CXHi := by
    dsimp only [bin4, LayerBinData.CXHi, LayerBinData.k, LayerBinData.ul]; norm_num1
  have hCX_hi30 : bin4.CXHi ≤ ((96532924647884627864050553455943 : ℝ) /
    125000000000000000000000000000) := by
    dsimp only [bin4, LayerBinData.CXHi, LayerBinData.k, LayerBinData.ul]; norm_num1
  have hCX_hi15 : bin4.CXHi ≤ ((772263397183077023 : ℝ) /
    1000000000000000) := le_trans hCX_hi30 (by norm_num1)
  have hxL_lo : ((3632710318434949 : ℝ) / 1000000000000000) ≤ bin4.xLHi := by
    dsimp only [bin4, LayerBinData.xLHi, LayerBinData.b0Lo, eps0Cert]; norm_num1
  have hxL_hi30 : bin4.xLHi ≤ ((1816355159217474910951360462773 : ℝ) /
    500000000000000000000000000000) := by
    dsimp only [bin4, LayerBinData.xLHi, LayerBinData.b0Lo, eps0Cert]; norm_num1
  have hcL := cLHi_bounds_of_factors bin4 ((112216368459863649 : ℝ) /
    40000000000000) ((2805409211496591863189383558519487 : ℝ) / 1000000000000000000000000000000)
    (by norm_num1) hCX_lo hCX_hi30 (by norm_num1) hxL_lo hxL_hi30 (by norm_num1) (by norm_num1)
  have hb0 : ((371945088525627 : ℝ) / 1000000000000000) ≤ bin4.b0Lo := by
    dsimp only [bin4, LayerBinData.b0Lo, eps0Cert]; norm_num1
  exact ⟨hcI, hcL.1, hcL.2, hCX_lo, hCX_hi15, hb0⟩

private lemma bin4_Hv_and_HT :
    bin4.Hv ≤ ((1190338201 : ℝ) / 100000) ∧
    bin4.HTHi ≤ ((4247146939 : ℝ) / 1000000) := by
  have hCL := bin4_cI_and_cL
  have hHv : bin4.Hv ≤ ((1190338201 : ℝ) / 100000) :=
    Hv_le_of_bounds bin4 ((3304371480741509 : ℝ) / 1000000000000) ((1005698861979477 : ℝ) /
    1000000000000) ((551430934604359 : ℝ) / 250000000000)
      (by dsimp only [bin4, LayerBinData.F0]; norm_num1)
      (by dsimp only [bin4, LayerBinData.CE, LayerBinData.k]; norm_num1)
      (by dsimp only [bin4, LayerBinData.Bv, LayerBinData.Tosc, sq1140Cert]; norm_num1)
      (by norm_num1)
  have hxT : bin4.xTHi ≤ ((4407770643658969 : ℝ) / 1000000000000000) :=
    xTHi_le_of_bounds bin4 ((371945088525627 : ℝ) / 1000000000000000) ((94684271152697 : ℝ) /
    200000000000000)
      (by dsimp only [bin4, LayerBinData.uh]; norm_num1) (by dsimp only [bin4]; norm_num1)
        (by dsimp only [bin4]; norm_num1)
      (by norm_num1) hCL.2.2.2.2.2 (by norm_num1)
      (by dsimp only [bin4, LayerBinData.CTsqHi, eps0Cert]; norm_num1)
      (by dsimp only [bin4, LayerBinData.uh]; norm_num1)
  have hHT : bin4.HTHi ≤ ((4247146939 : ℝ) / 1000000) :=
    HTHi_le_of_bounds bin4 ((41572178061 : ℝ) / 500000000000) ((843103863024589 : ℝ) /
    1000000000000)
      ((772263397183077023 : ℝ) / 1000000000000000) ((4407770643658969 : ℝ) / 1000000000000000)
      (by dsimp only [bin4, LayerBinData.pHi, LayerBinData.k, LayerBinData.uh]; norm_num1)
      (by dsimp only [bin4, LayerBinData.BTHi, LayerBinData.k, sq32Cert]; norm_num1)
      (le_trans (by norm_num1) hCL.2.2.2.1) hCL.2.2.2.2.1
      (by norm_num1) hxT (by norm_num1)
  exact ⟨hHv, hHT⟩

theorem bin4_wall_and_delta_bounds :
    (26206554019 : ℝ) / 500000000000 ≤ bin4.cILo ∧
    bin4.Hv ≤ (1190338201 : ℝ) / 100000 ∧
    bin4.HTHi ≤ (4247146939 : ℝ) / 1000000 ∧
    bin4.cLHi ≤ (701352303 : ℝ) / 250000 ∧
    binDeltaLoNat 4 ≤ bin4.exactDelta ∧
    bin4.exactPhiV ≤ (176641 : ℝ) / 4000000000 ∧
    bin4.exactCT ≤ (3173617 : ℝ) / 200000000000 := by
  have hCL := bin4_cI_and_cL
  have hHT := bin4_Hv_and_HT
  have hcL_pos : 0 < bin4.cLHi := lt_of_lt_of_le (by norm_num1) hCL.2.1
  refine ⟨le_trans (by norm_num1) hCL.1, hHT.1, hHT.2, le_trans hCL.2.2.1 (by norm_num1), ?_, ?_,
    ?_⟩
  · exact exactDelta_ge_of_bounds bin4
      (by dsimp only [bin4]; norm_num1) (by dsimp only [bin4, LayerBinData.W0]; norm_num1)
      (by norm_num1) hCL.1 hcL_pos hCL.2.2.1
      (by simp only [bin4, binDeltaLoNat, LayerBinData.W0]; norm_num1)
  · exact exactPhiV_le_of_bounds bin4
      (by dsimp only [bin4]; norm_num1) (by dsimp only [bin4, LayerBinData.W2]; norm_num1)
      (by norm_num1) hHT.1 (by norm_num1) hCL.2.1
      (by dsimp only [bin4, LayerBinData.W2]; norm_num1)
  · exact exactCT_le_of_bounds bin4
      (by dsimp only [bin4]; norm_num1) (by dsimp only [bin4, LayerBinData.W0]; norm_num1)
      (by norm_num1) hHT.2 (by norm_num1) hCL.2.1
      (by dsimp only [bin4, LayerBinData.W0]; norm_num1)

/-- Layer-cake bin 5 on `[997/1000, 499/500]` matching `lts/run.py` row 5. -/
noncomputable def bin5 : LayerBinData where
  zl := (997 : ℝ) / 1000
  zh := (499 : ℝ) / 500
  wm := 1
  a := (3098 : ℝ) / 3125
  ell := (10949 : ℝ) / 10000
  t0 := (731 : ℝ) / 100000
  tauV := (653 : ℝ) / 100000
  tauT := (171 : ℝ) / 100000
  B := (11517 : ℝ) / 10000
  betaL := (373 : ℝ) / 1000
  rEta := (679 : ℝ) / 20000
  theta := (503 : ℝ) / 2000
  gammaF := (683 : ℝ) / 1000
  D := (700997 : ℝ) / 500000
  cDip := (4299 : ℝ) / 100000
  cStar := (25873 : ℝ) / 250
  Lb0 := (1106511 : ℝ) / 500000
  Lb1 := (845529 : ℝ) / 500000
  Lb2 := (658523 : ℝ) / 500000
  Lb3 := (243629 : ℝ) / 250000
  Lb4 := (79013 : ℝ) / 125000
  pStarHi := (4856024057 : ℝ) / 3125000
  logC0 := (430913 : ℝ) / 1000000
  j1 := (420697 : ℝ) / 250000
  j0 := (1159959 : ℝ) / 1000000
  sqA0k := (129967951 : ℝ) / 100000000
  sqA2k := (26700477 : ℝ) / 50000000
  sqJ1 := (109985127 : ℝ) / 100000000

private lemma bin5_log_ladder :
    Real.log (1 / (1 - bin5.etaB (1 - bin5.t0))) ≤ bin5.Lb0 ∧
    Real.log (1 / (1 - bin5.etaB (95 / 100))) ≤ bin5.Lb1 ∧
    Real.log (1 / (1 - bin5.etaB (90 / 100))) ≤ bin5.Lb2 ∧
    Real.log (1 / (1 - bin5.etaB (83 / 100))) ≤ bin5.Lb3 ∧
    Real.log (1 / (1 - bin5.etaB (72 / 100))) ≤ bin5.Lb4 :=
  ⟨log_le_of_expTaylor5_sq6 ((10351832543 : ℝ) / 10000000000) ((10716043699 : ℝ) / 10000000000)
  ((2296671851 : ℝ) / 2000000000) ((13186753977 : ℝ) / 10000000000) ((4347262011 : ℝ) / 2500000000)
  ((30237899187 : ℝ) / 10000000000)
      (by dsimp only [bin5, LayerBinData.etaB]; norm_num1) (by dsimp only [bin5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin5, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin5, LayerBinData.etaB]; norm_num1),
   log_le_of_expTaylor5_sq6 ((5133874789 : ℝ) / 5000000000) ((10542668139 : ℝ) / 10000000000)
   ((2778696287 : ℝ) / 2500000000) ((1544230611 : ℝ) / 1250000000) ((15261748351 : ℝ) / 10000000000)
   ((1455756017 : ℝ) / 625000000)
      (by dsimp only [bin5, LayerBinData.etaB]; norm_num1) (by dsimp only [bin5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin5, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin5, LayerBinData.etaB]; norm_num1),
   log_le_of_expTaylor5_sq6 ((10207920481 : ℝ) / 10000000000) ((5210082027 : ℝ) / 5000000000)
   ((10857981891 : ℝ) / 10000000000) ((5894788537 : ℝ) / 5000000000) ((6949706379 : ℝ) / 5000000000)
   ((19319367501 : ℝ) / 10000000000)
      (by dsimp only [bin5, LayerBinData.etaB]; norm_num1) (by dsimp only [bin5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin5, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin5, LayerBinData.etaB]; norm_num1),
   log_le_of_expTaylor5_sq6 ((1015343331 : ℝ) / 1000000000) ((5154610399 : ℝ) / 5000000000)
   ((5314001673 : ℝ) / 5000000000) ((1411930689 : ℝ) / 1250000000) ((12758708931 : ℝ) / 10000000000)
   ((8139232679 : ℝ) / 5000000000)
      (by dsimp only [bin5, LayerBinData.etaB]; norm_num1) (by dsimp only [bin5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin5, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin5, LayerBinData.etaB]; norm_num1),
   log_le_of_expTaylor5_sq6 ((5049627799 : ℝ) / 5000000000) ((10199496363 : ℝ) / 10000000000)
   ((2080594521 : ℝ) / 2000000000) ((5411091951 : ℝ) / 5000000000) ((292799161 : ℝ) / 250000000)
   ((13717015789 : ℝ) / 10000000000)
      (by dsimp only [bin5, LayerBinData.etaB]; norm_num1) (by dsimp only [bin5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin5, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin5, LayerBinData.etaB]; norm_num1)⟩

private lemma bin5_ladder_P :
    (((3 / (4 * bin5.t0)) / 3) * ((6 / 5 : ℝ) / ((95 / 100 : ℝ) * bin5.rEta) +
      bin5.ladderC (1 - bin5.t0) bin5.Lb0) ≤ bin5.pStarHi) ∧
    (((3 / (4 * bin5.t0)) / 3) * ((6 / 5 : ℝ) / ((90 / 100 : ℝ) * bin5.rEta) +
      bin5.ladderC (95 / 100) bin5.Lb1) ≤ bin5.pStarHi) ∧
    (((3 * (bin5.dMin (90 / 100) - bin5.t0) / bin5.dMin (90 / 100) ^ 2) / 3) *
      ((6 / 5 : ℝ) / ((83 / 100 : ℝ) * bin5.rEta) + bin5.ladderC (90 / 100) bin5.Lb2) ≤
      bin5.pStarHi) ∧
    (((3 * (bin5.dMin (83 / 100) - bin5.t0) / bin5.dMin (83 / 100) ^ 2) / 3) *
      ((6 / 5 : ℝ) / ((72 / 100 : ℝ) * bin5.rEta) + bin5.ladderC (83 / 100) bin5.Lb3) ≤
      bin5.pStarHi) ∧
    (((3 * (bin5.dMin (72 / 100) - bin5.t0) / bin5.dMin (72 / 100) ^ 2) / 3) *
      ((6 / 5 : ℝ) / (bin5.mMin * bin5.rEta) + bin5.ladderC (72 / 100) bin5.Lb4) ≤
        bin5.pStarHi) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold LayerBinData.ladderC
    exact ladder_level_bound
      (by
        dsimp only [bin5]; norm_num1)
      (by
        dsimp only [bin5]; norm_num1)
      (by
        dsimp only [bin5, LayerBinData.etaB]; norm_num1)
  · unfold LayerBinData.ladderC
    exact ladder_level_bound
      (by
        dsimp only [bin5]; norm_num1)
      (by
        dsimp only [bin5]; norm_num1)
      (by
        dsimp only [bin5, LayerBinData.etaB]; norm_num1)
  · unfold LayerBinData.ladderC
    exact ladder_level_bound
      (by
        dsimp only [bin5, LayerBinData.dMin]; norm_num1)
      (by
        dsimp only [bin5, LayerBinData.dMin]; norm_num1)
      (by
        dsimp only [bin5, LayerBinData.dMin, LayerBinData.etaB]; norm_num1)
  · unfold LayerBinData.ladderC
    exact ladder_level_bound
      (by
        dsimp only [bin5, LayerBinData.dMin]; norm_num1)
      (by
        dsimp only [bin5, LayerBinData.dMin]; norm_num1)
      (by
        dsimp only [bin5, LayerBinData.dMin, LayerBinData.etaB]; norm_num1)
  · unfold LayerBinData.ladderC
    exact ladder_level_bound
      (by
        dsimp only [bin5, LayerBinData.dMin]; norm_num1)
      (by
        dsimp only [bin5, LayerBinData.dMin, LayerBinData.mMin]; norm_num1)
      (by
        dsimp only [bin5, LayerBinData.dMin, LayerBinData.mMin, LayerBinData.etaB]; norm_num1)

private lemma bin5_log_transport :
    Real.log bin5.c0m ≤ bin5.logC0 ∧
    Real.log (bin5.c0m / bin5.b0m) ≤ bin5.j1 ∧
    Real.log (1 + 2 * bin5.ell) ≤ bin5.j0 :=
  ⟨log_le_of_expTaylor5_sq6 ((10067557333 : ℝ) / 10000000000) ((2027114213 : ℝ) / 2000000000)
  ((10272980081 : ℝ) / 10000000000) ((5276705987 : ℝ) / 5000000000) ((11137450429 : ℝ) /
  10000000000) ((2480856041 : ℝ) / 2000000000)
      (by dsimp only [bin5, LayerBinData.c0m, LayerBinData.rLow]; norm_num1)
        (by dsimp only [bin5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin5, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin5, LayerBinData.c0m, LayerBinData.rLow]; norm_num1),
   log_le_of_expTaylor5_sq6 ((5133211439 : ℝ) / 5000000000) ((1053994387 : ℝ) / 1000000000)
   ((5554520839 : ℝ) / 5000000000) ((123410807 : ℝ) / 100000000) ((3807556821 : ℝ) / 2500000000)
   ((2899497789 : ℝ) / 1250000000)
      (by dsimp only [bin5, LayerBinData.c0m, LayerBinData.rLow,
        LayerBinData.b0m]; norm_num1) (by dsimp only [bin5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin5, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin5, LayerBinData.c0m, LayerBinData.rLow, LayerBinData.b0m]; norm_num1),
   log_le_of_expTaylor5_sq6 ((10182896023 : ℝ) / 10000000000) ((10369137141 : ℝ) / 10000000000)
   ((1343987563 : ℝ) / 1250000000) ((2890084111 : ℝ) / 2500000000) ((13364137869 : ℝ) / 10000000000)
   ((8930009049 : ℝ) / 5000000000)
      (by dsimp only [bin5]; norm_num1) (by dsimp only [bin5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin5, expTaylor5]; norm_num1)
      (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1) (by norm_num1)
      (by dsimp only [bin5]; norm_num1)⟩

private lemma bin5_envelopes_and_sqrts :
    A0New bin5.D bin5.b0m bin5.c0m ≤ bin5.A0Hi ∧
    A2New bin5.D bin5.b2m ≤ bin5.A2Hi ∧
    Real.sqrt (bin5.A0Hi / bin5.k) ≤ bin5.sqA0k ∧
    Real.sqrt (bin5.A2Hi / bin5.k) ≤ bin5.sqA2k ∧
    Real.sqrt ((1 + 3 * bin5.j1) / 5) ≤ bin5.sqJ1 := by
  have hD_pos : 0 < bin5.D := by dsimp only [bin5]; norm_num1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold LayerBinData.A0Hi
    exact A0New_le_rational_bound hD_pos
      (by dsimp only [bin5, LayerBinData.b0m]; norm_num1)
      (by dsimp only [bin5, LayerBinData.b0m]; norm_num1)
      (by dsimp only [bin5, LayerBinData.c0m, LayerBinData.rLow]; norm_num1)
      s3LoCert_pos s3LoCert_le_sqrt3 M0Const_le_M0HiCert bin5_log_transport.1
  · unfold LayerBinData.A2Hi
    exact A2New_le_rational_bound hD_pos
      (by dsimp only [bin5, LayerBinData.b2m]; norm_num1)
      (by dsimp only [bin5, LayerBinData.b2m]; norm_num1)
      s3LoCert_pos s3LoCert_le_sqrt3
  · rw [A0Hi_div_k_eq bin5 hD_pos.ne']
    exact sqrt_le_of_le_sq (by dsimp only [bin5]; norm_num1)
      (by dsimp only [bin5, LayerBinData.b0m, s3LoCert, M0HiCert]; norm_num1)
  · rw [A2Hi_div_k_eq bin5 hD_pos.ne']
    exact sqrt_le_of_le_sq (by dsimp only [bin5]; norm_num1)
      (by dsimp only [bin5, LayerBinData.b2m, s3LoCert]; norm_num1)
  · exact sqrt_le_of_le_sq (by dsimp only [bin5]; norm_num1) (by dsimp only [bin5]; norm_num1)

theorem bin5_valid : BinCertificateValid bin5 := by
  have hz : 0 < bin5.zl ∧ bin5.zl < bin5.zh ∧ bin5.zh ≤ 1 :=
    ⟨by dsimp only [bin5]; norm_num1,
    by dsimp only [bin5]; norm_num1,
    by dsimp only [bin5]; norm_num1⟩
  have hgeom : 0 < bin5.a ∧ bin5.a < 1 ∧ 1 < bin5.ell ∧ bin5.ell < bin5.D ∧ bin5.ell < bin5.B ∧
    bin5.D ^ 2 ≤ 2 * bin5.a ^ 2 :=
    ⟨by dsimp only [bin5]; norm_num1,
      by dsimp only [bin5]; norm_num1,
      by dsimp only [bin5]; norm_num1,
      by dsimp only [bin5]; norm_num1,
      by dsimp only [bin5]; norm_num1,
      by dsimp only [bin5]; norm_num1⟩
  have hpos : 0 < bin5.t0 ∧ bin5.t0 < (1 : ℝ) / 3 ∧ 0 < bin5.tauV ∧ 0 < bin5.tauT ∧ 0 < bin5.betaL ∧
      0 < bin5.rEta ∧ 0 < bin5.theta ∧ bin5.theta < 1 ∧ 0 < bin5.gammaF :=
    ⟨by dsimp only [bin5]; norm_num1,
      by dsimp only [bin5]; norm_num1,
      by dsimp only [bin5]; norm_num1,
      by dsimp only [bin5]; norm_num1,
      by dsimp only [bin5]; norm_num1,
      by dsimp only [bin5]; norm_num1,
      by dsimp only [bin5]; norm_num1,
      by dsimp only [bin5]; norm_num1,
      by dsimp only [bin5]; norm_num1⟩
  have hpLo : 0 < bin5.pLo := by
    dsimp only [bin5, LayerBinData.pLo, LayerBinData.k, LayerBinData.ul]; norm_num1
  have hb0Lo : 0 < bin5.b0Lo := by dsimp only [bin5, LayerBinData.b0Lo, eps0Cert]; norm_num1
  have hP := bin5_ladder_P
  have hE := bin5_envelopes_and_sqrts
  exact {
    z_range := hz
    w_range := ⟨by dsimp only [bin5]; norm_num1, by dsimp only [bin5]; norm_num1⟩
    geom := hgeom
    pos_params := hpos
    pLo_pos := hpLo
    dip_valid := ⟨by dsimp only [bin5]; norm_num1,
      by dsimp only [bin5]; norm_num1,
      by dsimp only [bin5]; norm_num1,
      by dsimp only [bin5, LayerBinData.etaV]; norm_num1⟩
    rLow_pos := by dsimp only [bin5, LayerBinData.rLow]; norm_num1
    ladder_cuts := ⟨by dsimp only [bin5, LayerBinData.mMin]; norm_num1,
      by norm_num1,
      by norm_num1,
      by norm_num1,
      by dsimp only [bin5]; norm_num1⟩
    eta_lt_one := ⟨by dsimp only [bin5, LayerBinData.etaB]; norm_num1,
      by dsimp only [bin5, LayerBinData.etaB]; norm_num1,
      by dsimp only [bin5, LayerBinData.etaB]; norm_num1,
      by dsimp only [bin5, LayerBinData.etaB]; norm_num1,
      by dsimp only [bin5, LayerBinData.etaB]; norm_num1⟩
    log_ladder := bin5_log_ladder
    ladder_dMin := ⟨by dsimp only [bin5, LayerBinData.dMin]; norm_num1,
      by dsimp only [bin5, LayerBinData.dMin]; norm_num1,
      by dsimp only [bin5, LayerBinData.dMin]; norm_num1⟩
    P0_le := hP.1
    P1_le := hP.2.1
    P2_le := hP.2.2.1
    P3_le := hP.2.2.2.1
    P4_le := hP.2.2.2.2
    transport_domain := ⟨by dsimp only [bin5, LayerBinData.b0m]; norm_num1,
      by dsimp only [bin5, LayerBinData.b0m]; norm_num1,
      by dsimp only [bin5, LayerBinData.c0m, LayerBinData.rLow]; norm_num1⟩
    log_transport := bin5_log_transport
    A0_bound := hE.1
    A2_bound := hE.2.1
    sqrt_bounds := ⟨hE.2.2.1, hE.2.2.2.1, hE.2.2.2.2⟩
    b0Lo_pos := hb0Lo
    walls_pos := walls_pos_of_basic bin5 hz.1 hz.2.1 (lt_trans
      (lt_trans zero_lt_one hgeom.2.2.1) hgeom.2.2.2.1)
      hgeom.2.2.1 (lt_trans (lt_trans zero_lt_one hgeom.2.2.1) hgeom.2.2.2.2.1)
      hpos.2.2.1 hpos.2.2.2.1 hpos.2.2.2.2.1 hpos.2.2.2.2.2.2.1 hpos.2.2.2.2.2.2.2.1
      hpLo (by dsimp only [bin5]; norm_num1) (by dsimp only [bin5]; norm_num1)
        (by dsimp only [bin5]; norm_num1) hb0Lo
  }

private lemma bin5_cI_and_cL :
    ((10971332200796755462880098447 : ℝ) / 200000000000000000000000000000) ≤ bin5.cILo ∧
    ((2741753924514753473 : ℝ) / 1000000000000000) ≤ bin5.cLHi ∧
    bin5.cLHi ≤ ((342719240564344211415107544152503 : ℝ) / 125000000000000000000000000000) ∧
    ((23901924204131271 : ℝ) / 31250000000000) ≤ bin5.CXHi ∧
    bin5.CXHi ≤ ((764861574532200673 : ℝ) / 1000000000000000) ∧
    ((18635136105303 : ℝ) / 50000000000000) ≤ bin5.b0Lo := by
  have hcI : ((10971332200796755462880098447 : ℝ) / 200000000000000000000000000000) ≤ bin5.cILo :=
    cILo_ge_of_bounds bin5 ((27209561260640278577561850143 : ℝ) /
      500000000000000000000000000000) (by dsimp only [bin5]; norm_num1)
      (by dsimp only [bin5, LayerBinData.pLo, LayerBinData.k, LayerBinData.ul]; norm_num1)
      (by dsimp only [bin5]; norm_num1)
  have hCX_lo : ((23901924204131271 : ℝ) / 31250000000000) ≤ bin5.CXHi := by
    dsimp only [bin5, LayerBinData.CXHi, LayerBinData.k, LayerBinData.ul]; norm_num1
  have hCX_hi30 : bin5.CXHi ≤ ((191215393633050168079219256301683 : ℝ) /
    250000000000000000000000000000) := by
    dsimp only [bin5, LayerBinData.CXHi, LayerBinData.k, LayerBinData.ul]; norm_num1
  have hCX_hi15 : bin5.CXHi ≤ ((764861574532200673 : ℝ) /
    1000000000000000) := le_trans hCX_hi30 (by norm_num1)
  have hxL_lo : ((3584640692914461 : ℝ) / 1000000000000000) ≤ bin5.xLHi := by
    dsimp only [bin5, LayerBinData.xLHi, LayerBinData.b0Lo, eps0Cert]; norm_num1
  have hxL_hi30 : bin5.xLHi ≤ ((3584640692914461283339811421227 : ℝ) /
    1000000000000000000000000000000) := by
    dsimp only [bin5, LayerBinData.xLHi, LayerBinData.b0Lo, eps0Cert]; norm_num1
  have hcL := cLHi_bounds_of_factors bin5 ((2741753924514753473 : ℝ) /
    1000000000000000) ((342719240564344211415107544152503 : ℝ) / 125000000000000000000000000000)
    (by norm_num1) hCX_lo hCX_hi30 (by norm_num1) hxL_lo hxL_hi30 (by norm_num1) (by norm_num1)
  have hb0 : ((18635136105303 : ℝ) / 50000000000000) ≤ bin5.b0Lo := by
    dsimp only [bin5, LayerBinData.b0Lo, eps0Cert]; norm_num1
  exact ⟨hcI, hcL.1, hcL.2, hCX_lo, hCX_hi15, hb0⟩

private lemma bin5_Hv_and_HT :
    bin5.Hv ≤ ((5955168001 : ℝ) / 500000) ∧
    bin5.HTHi ≤ ((859622499 : ℝ) / 200000) := by
  have hCL := bin5_cI_and_cL
  have hHv : bin5.Hv ≤ ((5955168001 : ℝ) / 500000) :=
    Hv_le_of_bounds bin5 ((3264010946589287 : ℝ) / 1000000000000) ((1023472546033359 : ℝ) /
    1000000000000) ((282937267833999 : ℝ) / 125000000000)
      (by dsimp only [bin5, LayerBinData.F0]; norm_num1)
      (by dsimp only [bin5, LayerBinData.CE, LayerBinData.k]; norm_num1)
      (by dsimp only [bin5, LayerBinData.Bv, LayerBinData.Tosc, sq1140Cert]; norm_num1)
      (by norm_num1)
  have hxT : bin5.xTHi ≤ ((2251594427399989 : ℝ) / 500000000000000) :=
    xTHi_le_of_bounds bin5 ((18635136105303 : ℝ) / 50000000000000) ((473852800599629 : ℝ) /
    1000000000000000)
      (by dsimp only [bin5, LayerBinData.uh]; norm_num1) (by dsimp only [bin5]; norm_num1)
        (by dsimp only [bin5]; norm_num1)
      (by norm_num1) hCL.2.2.2.2.2 (by norm_num1)
      (by dsimp only [bin5, LayerBinData.CTsqHi, eps0Cert]; norm_num1)
      (by dsimp only [bin5, LayerBinData.uh]; norm_num1)
  have hHT : bin5.HTHi ≤ ((859622499 : ℝ) / 200000) :=
    HTHi_le_of_bounds bin5 ((8678894353 : ℝ) / 100000000000) ((26678424609429 : ℝ) / 31250000000)
      ((764861574532200673 : ℝ) / 1000000000000000) ((2251594427399989 : ℝ) / 500000000000000)
      (by dsimp only [bin5, LayerBinData.pHi, LayerBinData.k, LayerBinData.uh]; norm_num1)
      (by dsimp only [bin5, LayerBinData.BTHi, LayerBinData.k, sq32Cert]; norm_num1)
      (le_trans (by norm_num1) hCL.2.2.2.1) hCL.2.2.2.2.1
      (by norm_num1) hxT (by norm_num1)
  exact ⟨hHv, hHT⟩

theorem bin5_wall_and_delta_bounds :
    (54856661003 : ℝ) / 1000000000000 ≤ bin5.cILo ∧
    bin5.Hv ≤ (5955168001 : ℝ) / 500000 ∧
    bin5.HTHi ≤ (859622499 : ℝ) / 200000 ∧
    bin5.cLHi ≤ (109670157 : ℝ) / 40000 ∧
    binDeltaLoNat 5 ≤ bin5.exactDelta ∧
    bin5.exactPhiV ≤ (3237451 : ℝ) / 100000000000 ∧
    bin5.exactCT ≤ (1467811 : ℝ) / 125000000000 := by
  have hCL := bin5_cI_and_cL
  have hHT := bin5_Hv_and_HT
  have hcL_pos : 0 < bin5.cLHi := lt_of_lt_of_le (by norm_num1) hCL.2.1
  refine ⟨le_trans (by norm_num1) hCL.1, hHT.1, hHT.2, le_trans hCL.2.2.1 (by norm_num1), ?_, ?_,
    ?_⟩
  · exact exactDelta_ge_of_bounds bin5
      (by dsimp only [bin5]; norm_num1) (by dsimp only [bin5, LayerBinData.W0]; norm_num1)
      (by norm_num1) hCL.1 hcL_pos hCL.2.2.1
      (by simp only [bin5, binDeltaLoNat, LayerBinData.W0]; norm_num1)
  · exact exactPhiV_le_of_bounds bin5
      (by dsimp only [bin5]; norm_num1) (by dsimp only [bin5, LayerBinData.W2]; norm_num1)
      (by norm_num1) hHT.1 (by norm_num1) hCL.2.1
      (by dsimp only [bin5, LayerBinData.W2]; norm_num1)
  · exact exactCT_le_of_bounds bin5
      (by dsimp only [bin5]; norm_num1) (by dsimp only [bin5, LayerBinData.W0]; norm_num1)
      (by norm_num1) hHT.2 (by norm_num1) hCL.2.1
      (by dsimp only [bin5, LayerBinData.W0]; norm_num1)

end LiebOxford

end

end Papers.lieb_oxford_screening
