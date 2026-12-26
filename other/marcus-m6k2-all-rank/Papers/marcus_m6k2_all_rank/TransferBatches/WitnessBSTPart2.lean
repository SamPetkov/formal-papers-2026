module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Complete Unconditional Resolution of Marcus's Block-Permanent Conjecture at
Order Six via a Three-Channel Multi-Bend Walled-Brauer Decomposition and Exact Rational LDL^T
Certificates",
Hexagon 2612.01617v1 (2026), https://hexagonmath.org/2612.01617v1, CC BY 4.0.
Adapted from:
https://github.com/SamPetkov/marcus-m6k2-all-rank-lean/tree/a6dce2be715c915219d20857f9a04a78dfa0332c
-/

public import Papers.marcus_m6k2_all_rank.TransferBatches.WitnessBSTPart1

/-!
# Witness BST Tables (Part 2)
-/

namespace Papers.marcus_m6k2_all_rank

@[expose] public section

/- Balanced BST of all `1,815` exact `S_6` witness permutations into `pureOrbs397Tree`. -/


namespace Marcus62

/-- Auxiliary def `witNode58`. -/
def witNode58 : WTree := .node 69012222 271 22830 34530 witSub56 witSub57
/-- Auxiliary def `witNode59`. -/
def witNode59 : WTree := .node 68830782 353 1905 10505 witNode55 witNode58
/-- Auxiliary def `witNode60`. -/
def witNode60 : WTree := .node 67729983 233 1905 10505 witNode52 witNode59
/-- Auxiliary def `witNode61`. -/
def witNode61 : WTree := .node 65001327 154 8415 16990 witNode45 witNode60
/-- Auxiliary def `witNode62`. -/
def witNode62 : WTree := .node 48087024 227 5685 13085 witNode30 witNode61
/-- Auxiliary def `witSub63`. -/
def witSub63 : WTree :=
  .node 69220920 311 30750 36150
  (.node 69206131 101 44790 44790
    (.node 69198571 136 44750 44725
      (.node 69197331 23 38310 38310
        (.node 69197311 100 38310 38310 .leaf .leaf)
        (.node 69197442 272 38310 38310 .leaf .leaf))
      (.node 69202330 188 38130 38130
        (.node 69201222 371 22830 34530 .leaf .leaf)
        (.node 69202419 322 38130 38130 .leaf .leaf)))
    (.node 69213858 61 29670 29670
      (.node 69206262 273 44790 44790
        (.node 69206151 24 44790 44790 .leaf .leaf)
        (.node 69213780 277 29670 29670 .leaf .leaf))
      (.node 69215082 267 29670 29670
        (.node 69214971 18 29670 29670 .leaf .leaf)
        (.leaf))))
  (.node 69229320 315 38270 38245
    (.node 69223902 270 30750 36150
      (.node 69222678 65 30750 36150
        (.node 69222600 281 30750 36150 .leaf .leaf)
        (.node 69223791 21 30750 36150 .leaf .leaf))
      (.node 69228942 329 38310 38310
        (.node 69226291 127 38270 38245 .leaf .leaf)
        (.leaf)))
    (.node 69231498 66 38310 38310
      (.node 69229740 312 38310 38310
        (.node 69229651 163 38310 38310 .leaf .leaf)
        (.node 69231420 283 38310 38310 .leaf .leaf))
      (.node 69232722 271 38310 38310
        (.node 69232611 22 38310 38310 .leaf .leaf)
        (.leaf))))

/-- Auxiliary def `witSub64`. -/
def witSub64 : WTree :=
  .node 69417831 19 27150 27150
  (.node 69370497 66 12300 17850
    (.node 69354978 62 12300 17850
      (.node 69352857 61 38070 37920
        (.node 69270537 5 38130 38130 .leaf .leaf)
        (.node 69354900 279 2050 8525 .leaf .leaf))
      (.node 69366444 50 37920 38070
        (.node 69366366 225 32240 30040 .leaf .leaf)
        (.leaf)))
    (.node 69394128 154 8840 19690
      (.node 69382662 267 38130 38130
        (.node 69382551 18 38130 38130 .leaf .leaf)
        (.node 69394017 13 38310 38310 .leaf .leaf))
      (.node 69416718 63 38310 38310
        (.node 69416640 279 38310 38310 .leaf .leaf)
        (.leaf))))
  (.node 70142604 44 41820 40770
    (.node 70057722 9 42450 43350
      (.node 70056531 95 41715 40340
        (.node 69417942 268 27150 27150 .leaf .leaf)
        (.node 70056609 27 41850 41850 .leaf .leaf))
      (.node 70142526 185 39370 39220
        (.node 70057833 94 41715 40340 .leaf .leaf)
        (.leaf)))
    (.node 70170288 154 8950 23650
      (.node 70144809 36 40980 42180
        (.node 70144731 130 2510 25085 .leaf .leaf)
        (.node 70170177 13 42270 42270 .leaf .leaf))
      (.node 70172493 118 8990 25090
        (.node 70172382 11 43710 43710 .leaf .leaf)
        (.leaf))))

/-- Auxiliary def `witNode65`. -/
def witNode65 : WTree := .node 69269424 18 38070 37920 witSub63 witSub64
/-- Auxiliary def `witSub66`. -/
def witSub66 : WTree :=
  .node 71758266 240 3835 26285
  (.node 70327383 19 12300 17850
    (.node 70205568 166 8410 15910
      (.node 70204344 44 11580 25230
        (.node 70204266 167 1930 15905 .leaf .leaf)
        (.node 70205457 14 22830 34530 .leaf .leaf))
      (.node 70242942 2 42450 43350
        (.node 70241829 5 41850 41850 .leaf .leaf)
        (.node 70325262 18 41820 40770 .leaf .leaf)))
    (.node 70366422 4 43350 42450
      (.node 70342902 22 12300 17850
        (.node 70338849 15 40920 40920 .leaf .leaf)
        (.node 70354956 5 42270 42270 .leaf .leaf))
      (.node 70390236 6 43350 42450
        (.node 70389123 19 43260 41160 .leaf .leaf)
        (.leaf))))
  (.node 72139977 69 33030 22380
    (.node 72119445 253 31735 22360
      (.node 71952999 348 44790 44790
        (.node 71807022 42 41850 41850 .leaf .leaf)
        (.node 71954757 77 28830 14130 .leaf .leaf))
      (.node 72138219 326 13065 13065
        (.node 72131157 62 35310 15210 .leaf .leaf)
        (.leaf)))
    (.node 72192651 124 3835 26285
      (.node 72147039 331 44790 44790
        (.node 72146346 210 3835 26285 .leaf .leaf)
        (.node 72148797 73 42180 40980 .leaf .leaf))
      (.node 72195102 57 22410 34110
        (.node 72193344 239 3735 24785 .leaf .leaf)
        (.leaf))))

/-- Auxiliary def `witSub67`. -/
def witSub67 : WTree :=
  .node 72578037 5 42450 43350
  (.node 72522582 267 42450 43350
    (.node 72392487 154 8955 24730
      (.node 72325197 71 25590 12840
        (.node 72323439 345 44790 44790 .leaf .leaf)
        (.node 72392376 13 42450 43350 .leaf .leaf))
      (.node 72522471 18 42450 43350
        (.node 72480939 357 23010 35610 .leaf .leaf)
        (.leaf)))
    (.node 72536379 325 23010 35610
      (.node 72524787 166 8990 25090
        (.node 72524676 14 43710 43710 .leaf .leaf)
        (.node 72535182 364 35225 7400 .leaf .leaf))
      (.node 72540222 271 35610 23010
        (.node 72540111 22 35610 23010 .leaf .leaf)
        (.leaf))))
  (.node 72727977 15 44790 44790
    (.node 72720402 321 31425 14350
      (.node 72716511 19 35610 23010
        (.node 72674979 346 32525 6975 .leaf .leaf)
        (.node 72716622 268 35610 23010 .leaf .leaf))
      (.node 72725442 268 43350 42450
        (.node 72725331 19 43350 42450 .leaf .leaf)
        (.leaf)))
    (.node 72765462 4 44610 44610
      (.node 72729348 255 3835 26285
        (.node 72728088 206 9020 26170 .leaf .leaf)
        (.node 72730419 326 23010 35610 .leaf .leaf))
      (.node 72774393 118 9020 26170
        (.node 72774282 11 44790 44790 .leaf .leaf)
        (.leaf))))

/-- Auxiliary def `witNode68`. -/
def witNode68 : WTree := .node 72304665 236 7075 34025 witSub66 witSub67
/-- Auxiliary def `witNode69`. -/
def witNode69 : WTree := .node 70202586 168 8410 15910 witNode65 witNode68
/-- Auxiliary def `witSub70`. -/
def witSub70 : WTree :=
  .node 73066077 78 22380 33030
  (.node 73050480 285 2105 3305
    (.node 72905622 363 42450 43350
      (.node 72860199 353 42450 43350
        (.node 72776724 230 8955 24730 .leaf .leaf)
        (.node 72860325 192 7075 34025 .leaf .leaf))
      (.node 72910551 21 42450 43350
        (.node 72906819 314 42450 43350 .leaf .leaf)
        (.node 72910662 270 42450 43350 .leaf .leaf)))
    (.node 73059378 63 41820 40770
      (.node 73057257 61 41820 40770
        (.node 73050558 64 12630 12630 .leaf .leaf)
        (.node 73059300 296 38310 38310 .leaf .leaf))
      (.node 73064319 337 44790 44790
        (.node 73063500 314 35225 7400 .leaf .leaf)
        (.leaf))))
  (.node 73090842 363 42270 42270
    (.node 73078242 268 29130 21930
      (.node 73068198 75 44790 44790
        (.node 73068120 298 44790 44790 .leaf .leaf)
        (.node 73078131 19 29130 21930 .leaf .leaf))
      (.node 73087062 267 42270 42270
        (.node 73086951 18 42270 42270 .leaf .leaf)
        (.leaf)))
    (.node 73103400 267 41715 40340
      (.node 73095771 21 42270 42270
        (.node 73092039 321 38130 38130 .leaf .leaf)
        (.node 73095882 270 42270 42270 .leaf .leaf))
      (.node 73104591 17 36150 30750
        (.node 73103478 58 41850 41850 .leaf .leaf)
        (.leaf))))

/-- Auxiliary def `witSub71`. -/
def witSub71 : WTree :=
  .node 73167423 44 11610 26310
  (.node 73121118 63 11580 25230
    (.node 73113411 20 43710 43710
      (.node 73112220 280 43710 43710
        (.node 73110540 310 43710 43710 .leaf .leaf)
        (.node 73112298 64 43710 43710 .leaf .leaf))
      (.node 73121040 282 38310 38310
        (.node 73113522 269 43710 43710 .leaf .leaf)
        (.leaf)))
    (.node 73165245 170 8415 16990
      (.node 73122342 268 22830 34530
        (.node 73122231 19 22830 34530 .leaf .leaf)
        (.node 73164867 171 1935 16985 .leaf .leaf))
      (.node 73167345 167 1935 16985
        (.node 73165665 168 8415 16990 .leaf .leaf)
        (.leaf))))
  (.node 73249539 334 44790 44790
    (.node 73237905 209 2150 17525
      (.node 73168647 166 8415 16990
        (.node 73168536 14 23010 35610 .leaf .leaf)
        (.node 73231080 347 11825 3525 .leaf .leaf))
      (.node 73248720 315 28745 6320
        (.node 73237983 51 12900 26850 .leaf .leaf)
        (.leaf)))
    (.node 73265556 15 43710 43710
      (.node 73253340 294 44790 44790
        (.node 73251297 74 25590 12840 .leaf .leaf)
        (.node 73253418 72 44790 44790 .leaf .leaf))
      (.node 73276062 364 28745 6320
        (.node 73265667 206 8990 25090 .leaf .leaf)
        (.leaf))))

/-- Auxiliary def `witNode72`. -/
def witNode72 : WTree := .node 73104702 266 36150 30750 witSub70 witSub71
/-- Auxiliary def `witSub73`. -/
def witSub73 : WTree :=
  .node 73441206 244 39800 43000
  (.node 73353084 19 44550 44400
    (.node 73297518 63 11610 26310
      (.node 73281102 271 29130 21930
        (.node 73280991 22 29130 21930 .leaf .leaf)
        (.node 73297440 282 30750 36150 .leaf .leaf))
      (.node 73298742 268 23010 35610
        (.node 73298631 19 23010 35610 .leaf .leaf)
        (.leaf)))
    (.node 73436517 62 44550 44400
      (.node 73425120 325 8530 8530
        (.node 73354197 6 44610 44610 .leaf .leaf)
        (.node 73425246 181 44155 44355 .leaf .leaf))
      (.node 73438638 67 44550 44400
        (.node 73438560 292 44790 44790 .leaf .leaf)
        (.leaf))))
  (.node 73466211 19 44610 44610
    (.node 73445337 70 12300 17850
      (.node 73442886 170 3835 26285
        (.node 73441284 51 44400 44550 .leaf .leaf)
        (.node 73443579 323 8530 8530 .leaf .leaf))
      (.node 73462479 310 24730 8955
        (.node 73461282 321 23650 8950 .leaf .leaf)
        (.leaf)))
    (.node 73470228 242 39835 43060
      (.node 73468857 14 44790 44790
        (.node 73466322 268 44610 44610 .leaf .leaf)
        (.node 73468968 166 9020 26170 .leaf .leaf))
      (.node 73489002 314 1935 16985
        (.node 73471299 316 44610 44610 .leaf .leaf)
        (.leaf))))

/-- Auxiliary def `witSub74`. -/
def witSub74 : WTree :=
  .node 74037228 245 11860 16485
  (.node 73952115 145 1905 10505
    (.node 73492671 20 44790 44790
      (.node 73491480 280 44790 44790
        (.node 73489800 310 44790 44790 .leaf .leaf)
        (.node 73491558 64 44790 44790 .leaf .leaf))
      (.node 73949464 110 43000 39800
        (.node 73492782 269 44790 44790 .leaf .leaf)
        (.leaf)))
    (.node 73957044 12 21930 29130
      (.node 73953312 144 8385 10510
        (.node 73953223 142 21930 29130 .leaf .leaf)
        (.node 73957024 89 21930 29130 .leaf .leaf))
      (.node 73999339 205 27150 27150
        (.node 73957155 138 8385 10510 .leaf .leaf)
        (.leaf))))
  (.node 74096380 93 43350 42450
    (.node 74087691 154 8620 16270
      (.node 74071815 118 8620 16270
        (.node 74071704 11 30390 34890 .leaf .leaf)
        (.node 74087580 13 30390 34890 .leaf .leaf))
      (.node 74092668 241 11860 16485
        (.node 74092579 176 23010 35610 .leaf .leaf)
        (.leaf)))
    (.node 74505124 110 44295 44120
      (.node 74096511 214 8980 23830
        (.node 74096400 16 43350 42450 .leaf .leaf)
        (.node 74503464 33 44550 44400 .leaf .leaf))
      (.node 74508883 139 44610 44610
        (.node 74507775 145 1870 8345 .leaf .leaf)
        (.leaf))))

/-- Auxiliary def `witNode75`. -/
def witNode75 : WTree := .node 73489380 313 23010 35610 witSub73 witSub74
/-- Auxiliary def `witNode76`. -/
def witNode76 : WTree := .node 73277259 317 44610 44610 witNode72 witNode75
/-- Auxiliary def `witNode77`. -/
def witNode77 : WTree := .node 72775653 135 7075 34025 witNode69 witNode76
/-- Auxiliary def `witSub78`. -/
def witSub78 : WTree :=
  .node 74611782 42 17700 17700
  (.node 74596263 46 11220 17670
    (.node 74591565 179 2950 8375
      (.node 74512704 12 44610 44610
        (.node 74512684 89 44610 44610 .leaf .leaf)
        (.node 74512815 138 9015 25990 .leaf .leaf))
      (.node 74594142 48 11220 17670
        (.node 74592384 184 1870 8345 .leaf .leaf)
        (.node 74596185 178 1870 8345 .leaf .leaf)))
    (.node 74604642 45 17700 17700
      (.node 74603130 39 30750 36150
        (.node 74601372 164 2950 8375 .leaf .leaf)
        (.node 74604564 172 2950 8375 .leaf .leaf))
      (.node 74610192 152 2950 8375
        (.node 74610024 157 2950 8375 .leaf .leaf)
        (.leaf))))
  (.node 74632215 14 20670 26970
    (.node 74629344 168 8350 8350
      (.node 74613384 162 2950 8375
        (.node 74611950 41 44790 44790 .leaf .leaf)
        (.node 74613462 43 17700 17700 .leaf .leaf))
      (.node 74631102 44 11220 17670
        (.node 74631024 167 1870 8345 .leaf .leaf)
        (.leaf)))
    (.node 74637744 160 8350 8350
      (.node 74634715 119 44750 44725
        (.node 74632326 166 8350 8350 .leaf .leaf)
        (.node 74637366 161 1870 8345 .leaf .leaf))
      (.node 74638164 157 8350 8350
        (.node 74638075 155 44790 44790 .leaf .leaf)
        (.leaf))))

/-- Auxiliary def `witSub79`. -/
def witSub79 : WTree :=
  .node 75705462 48 17910 19860
  (.node 74656245 150 16990 8415
    (.node 74653404 26 30750 36150
      (.node 74641035 13 20670 26970
        (.node 74639922 42 11220 17670 .leaf .leaf)
        (.node 74641146 154 8350 8350 .leaf .leaf))
      (.node 74655615 148 30685 36110
        (.node 74653824 4 30750 36150 .leaf .leaf)
        (.leaf)))
    (.node 74965118 393 36120 30720
      (.node 74658003 40 17700 17700
        (.node 74657925 149 16990 8415 .leaf .leaf)
        (.node 74754761 394 16555 12280 .leaf .leaf))
      (.node 75703704 182 2985 10535
        (.node 75134420 393 29670 29670 .leaf .leaf)
        (.leaf))))
  (.node 75986106 56 30750 36150
    (.node 75844818 80 17910 19860
      (.node 75842918 376 2985 10535
        (.node 75754718 387 38125 38125 .leaf .leaf)
        (.node 75843060 352 38310 38310 .leaf .leaf))
      (.node 75970230 37 36150 30750
        (.node 75949178 377 30745 36145 .leaf .leaf)
        (.leaf)))
    (.node 76180146 53 38310 38310
      (.node 76093542 44 17910 19860
        (.node 76091784 168 2985 10535 .leaf .leaf)
        (.node 76155450 36 36150 30750 .leaf .leaf))
      (.node 76205997 77 43260 41160
        (.node 76204239 341 38310 38310 .leaf .leaf)
        (.leaf))))

/-- Auxiliary def `witNode80`. -/
def witNode80 : WTree := .node 74639844 156 1870 8345 witSub78 witSub79
/-- Auxiliary def `witSub81`. -/
def witSub81 : WTree :=
  .node 76483224 156 1905 10505
  (.node 76398137 382 44790 44790
    (.node 76374186 54 44790 44790
      (.node 76356546 53 30750 36150
        (.node 76328438 377 38310 38310 .leaf .leaf)
        (.node 76365366 56 38310 38310 .leaf .leaf))
      (.node 76389459 343 38310 38310
        (.node 76389317 383 38310 38310 .leaf .leaf)
        (.node 76391217 83 38310 38310 .leaf .leaf)))
    (.node 76426938 66 44760 44760
      (.node 76400037 82 11370 12270
        (.node 76398279 342 44790 44790 .leaf .leaf)
        (.node 76425180 312 44750 44725 .leaf .leaf))
      (.node 76481544 157 8385 10510
        (.node 76481455 155 43710 43710 .leaf .leaf)
        (.leaf))))
  (.node 76553862 53 12720 20370
    (.node 76500691 264 20490 20490
      (.node 76484415 13 21930 29130
        (.node 76483302 42 11430 19830 .leaf .leaf)
        (.node 76484526 154 8385 10510 .leaf .leaf))
      (.node 76553784 217 2120 11045
        (.node 76528390 237 30750 36150 .leaf .leaf)
        (.leaf)))
    (.node 76581435 16 36150 30750
      (.node 76569738 77 30750 36150
        (.node 76569660 303 30750 36150 .leaf .leaf)
        (.node 76581415 93 36150 30750 .leaf .leaf))
      (.node 76597291 101 30750 36150
        (.node 76581546 214 8780 12130 .leaf .leaf)
        (.leaf))))

/-- Auxiliary def `witSub82`. -/
def witSub82 : WTree :=
  .node 76678566 166 8385 10510
  (.node 76623882 271 29670 29670
    (.node 76622580 283 29670 29670
      (.node 76620811 163 29670 29670
        (.node 76597422 273 30750 36150 .leaf .leaf)
        (.node 76620900 312 29670 29670 .leaf .leaf))
      (.node 76623771 22 29670 29670
        (.node 76622658 66 29670 29670 .leaf .leaf)
        (.leaf)))
    (.node 76677264 167 1905 10505
      (.node 76675164 170 8385 10510
        (.node 76674786 171 1905 10505 .leaf .leaf)
        (.node 76675584 168 8385 10510 .leaf .leaf))
      (.node 76678455 14 21930 29130
        (.node 76677342 44 11430 19830 .leaf .leaf)
        (.leaf))))
  (.node 76766655 15 36150 30750
    (.node 76761657 74 25800 25800
      (.node 76739082 51 12720 20370
        (.node 76739004 209 2120 11045 .leaf .leaf)
        (.node 76759899 334 38310 38310 .leaf .leaf))
      (.node 76763778 72 38310 38310
        (.node 76763700 294 38310 38310 .leaf .leaf)
        (.leaf)))
    (.node 76791462 271 30390 34890
      (.node 76787619 317 38130 38130
        (.node 76766766 206 8780 12130 .leaf .leaf)
        (.node 76791351 22 30390 34890 .leaf .leaf))
      (.node 76807878 63 11430 19830
        (.node 76807800 282 29670 29670 .leaf .leaf)
        (.leaf))))

/-- Auxiliary def `witNode83`. -/
def witNode83 : WTree := .node 76597311 24 30750 36150 witSub81 witSub82
/-- Auxiliary def `witNode84`. -/
def witNode84 : WTree := .node 76310378 384 44605 44605 witNode80 witNode83
/-- Auxiliary def `witSub85`. -/
def witSub85 : WTree :=
  .node 76953120 320 43670 43645
  (.node 76940100 301 30750 36150
    (.node 76909697 385 38310 38310
      (.node 76888771 262 27150 27150
        (.node 76809102 268 21930 29130 .leaf .leaf)
        (.node 76908070 228 38310 38310 .leaf .leaf))
      (.node 76916890 226 44790 44790
        (.node 76916470 235 43710 43710 .leaf .leaf)
        (.node 76926660 360 42450 43350 .leaf .leaf)))
    (.node 76946877 82 38310 38310
      (.node 76944977 381 38310 38310
        (.node 76940178 70 38070 37920 .leaf .leaf)
        (.node 76945119 338 38310 38310 .leaf .leaf))
      (.node 76948998 76 38310 38310
        (.node 76948920 299 38310 38310 .leaf .leaf)
        (.leaf))))
  (.node 76967862 271 38130 38130
    (.node 76957740 297 44790 44790
      (.node 76953939 336 44790 44790
        (.node 76953797 380 44790 44790 .leaf .leaf)
        (.node 76955697 81 44790 44790 .leaf .leaf))
      (.node 76967751 22 38130 38130
        (.node 76957818 74 44790 44790 .leaf .leaf)
        (.leaf)))
    (.node 76976571 24 38310 38310
      (.node 76972839 322 44610 44610
        (.node 76972750 188 44610 44610 .leaf .leaf)
        (.node 76976551 101 38310 38310 .leaf .leaf))
      (.node 76977811 134 44750 44725
        (.node 76976682 273 38310 38310 .leaf .leaf)
        (.leaf))))

/-- Auxiliary def `witSub86`. -/
def witSub86 : WTree :=
  .node 77003142 267 30750 36150
  (.node 76993020 281 29670 29670
    (.node 76985391 23 44790 44790
      (.node 76981659 320 38130 38130
        (.node 76981570 186 38130 38130 .leaf .leaf)
        (.node 76985371 100 44790 44790 .leaf .leaf))
      (.node 76991340 311 29670 29670
        (.node 76985502 272 44790 44790 .leaf .leaf)
        (.leaf)))
    (.node 77001840 277 30750 36150
      (.node 76994211 21 29670 29670
        (.node 76993098 65 29670 29670 .leaf .leaf)
        (.node 76994322 270 29670 29670 .leaf .leaf))
      (.node 77003031 18 30750 36150
        (.node 77001918 61 30750 36150 .leaf .leaf)
        (.leaf))))
  (.node 77010738 66 44790 44790
    (.node 77008891 163 44790 44790
      (.node 77008182 329 44790 44790
        (.node 77005531 127 44750 44725 .leaf .leaf)
        (.node 77008560 315 44750 44725 .leaf .leaf))
      (.node 77010660 283 44790 44790
        (.node 77008980 312 44790 44790 .leaf .leaf)
        (.leaf)))
    (.node 77035224 11 38130 38130
      (.node 77011962 271 44790 44790
        (.node 77011851 22 44790 44790 .leaf .leaf)
        (.node 77025984 32 38070 37920 .leaf .leaf))
      (.node 77061264 26 38310 38310
        (.node 77035335 118 8835 19510 .leaf .leaf)
        (.leaf))))

/-- Auxiliary def `witNode87`. -/
def witNode87 : WTree := .node 76980462 372 42450 43350 witSub85 witSub86
/-- Auxiliary def `witSub88`. -/
def witSub88 : WTree :=
  .node 77179431 21 36150 30750
  (.node 77148588 211 36085 30710
    (.node 77065863 40 17910 19860
      (.node 77064105 150 17025 10575
        (.node 77063475 148 38245 38270 .leaf .leaf)
        (.node 77065785 149 17025 10575 .leaf .leaf))
      (.node 77118783 55 13800 21450
        (.node 77118705 229 2300 12125 .leaf .leaf)
        (.leaf)))
    (.node 77176560 311 36150 30750
      (.node 77151780 287 36150 30750
        (.node 77150346 46 36150 30750 .leaf .leaf)
        (.node 77151858 69 36150 30750 .leaf .leaf))
      (.node 77178318 65 36150 30750
        (.node 77178240 281 36150 30750 .leaf .leaf)
        (.leaf))))
  (.node 77278531 252 30750 36150
    (.node 77236320 16 44610 44610
      (.node 77227080 37 44550 44400
        (.node 77179542 270 36150 30750 .leaf .leaf)
        (.node 77236300 93 44610 44610 .leaf .leaf))
      (.node 77273501 378 30750 36150
        (.node 77236431 214 9015 25990 .leaf .leaf)
        (.leaf)))
    (.node 77333918 375 36150 30750
      (.node 77319879 79 30750 36150
        (.node 77319801 306 30750 36150 .leaf .leaf)
        (.node 77333808 213 36085 30710 .leaf .leaf))
      (.node 77337000 289 36150 30750
        (.node 77335566 48 36150 30750 .leaf .leaf)
        (.leaf))))

/-- Auxiliary def `witSub89`. -/
def witSub89 : WTree :=
  .node 77372280 283 43710 43710
  (.node 77361780 312 36150 30750
    (.node 77345820 289 43710 43710
      (.node 77342738 375 43710 43710
        (.node 77342628 213 43645 43670 .leaf .leaf)
        (.node 77344386 48 43710 43710 .leaf .leaf))
      (.node 77361691 163 36150 30750
        (.node 77345898 70 43710 43710 .leaf .leaf)
        (.leaf)))
    (.node 77364762 271 36150 30750
      (.node 77363538 66 36150 30750
        (.node 77363460 283 36150 30750 .leaf .leaf)
        (.node 77364651 22 36150 30750 .leaf .leaf))
      (.node 77370600 312 43710 43710
        (.node 77370511 163 43710 43710 .leaf .leaf)
        (.leaf))))
  (.node 77396871 151 44725 44750
    (.node 77394220 106 44790 44790
      (.node 77373471 22 43710 43710
        (.node 77372358 66 43710 43710 .leaf .leaf)
        (.node 77373582 271 43710 43710 .leaf .leaf))
      (.node 77395080 7 44790 44790
        (.node 77394660 29 44790 44790 .leaf .leaf)
        (.leaf)))
    (.node 77399259 60 44790 44790
      (.node 77397501 308 44790 44790
        (.node 77396981 374 44790 44790 .leaf .leaf)
        (.node 77399181 276 44790 44790 .leaf .leaf))
      (.node 77430360 13 38130 38130
        (.node 77421120 34 38070 37920 .leaf .leaf)
        (.leaf))))

/-- Auxiliary def `witNode90`. -/
def witNode90 : WTree := .node 77337078 70 36150 30750 witSub88 witSub89
/-- Auxiliary def `witNode91`. -/
def witNode91 : WTree := .node 77061684 4 38310 38310 witNode87 witNode90
/-- Auxiliary def `witNode92`. -/
def witNode92 : WTree := .node 76808991 19 21930 29130 witNode84 witNode91
/-- Auxiliary def `witNode93`. -/
def witNode93 : WTree := .node 74508972 141 8350 8350 witNode77 witNode92
/-- Auxiliary def `witSub94`. -/
def witSub94 : WTree :=
  .node 77566320 277 38310 38310
  (.node 77538426 42 38310 38310
    (.node 77520786 47 36150 30750
      (.node 77513841 290 38310 38310
        (.node 77511798 66 11220 17670 .leaf .leaf)
        (.node 77513919 65 11220 17670 .leaf .leaf))
      (.node 77522298 64 17700 17700
        (.node 77522220 288 36150 30750 .leaf .leaf)
        (.node 77538258 61 38280 38280 .leaf .leaf)))
    (.node 77548758 63 11220 17670
      (.node 77539938 62 17700 17700
        (.node 77539860 282 2950 8375 .leaf .leaf)
        (.node 77548680 282 36150 30750 .leaf .leaf))
      (.node 77549982 268 20670 26970
        (.node 77549871 19 20670 26970 .leaf .leaf)
        (.leaf))))
  (.node 77584479 58 38310 38310
    (.node 77579880 27 38310 38310
      (.node 77567511 18 38310 38310
        (.node 77566398 61 38310 38310 .leaf .leaf)
        (.node 77567622 267 38310 38310 .leaf .leaf))
      (.node 77584401 274 38310 38310
        (.node 77580300 5 38310 38310 .leaf .leaf)
        (.leaf)))
    (.node 78112068 257 25720 24470
      (.node 78032325 11 42450 43350
        (.node 78028593 131 8955 24730 .leaf .leaf)
        (.node 78032436 118 8955 24730 .leaf .leaf))
      (.node 78162531 166 8620 16270
        (.node 78162420 14 30390 34890 .leaf .leaf)
        (.leaf))))

/-- Auxiliary def `witSub95`. -/
def witSub95 : WTree :=
  .node 78522276 6 30390 34890
  (.node 78486324 21 43260 41160
    (.node 78393525 11 41820 40770
      (.node 78180060 13 43350 42450
        (.node 78164736 94 43010 41060 .leaf .leaf)
        (.node 78180171 154 8980 23830 .leaf .leaf))
      (.node 78484203 22 11220 17670
        (.node 78402765 4 42270 42270 .leaf .leaf)
        (.leaf)))
    (.node 78510831 13 43260 41160
      (.node 78494703 20 30300 33600
        (.node 78493191 14 30300 33600 .leaf .leaf)
        (.node 78510663 18 43080 41130 .leaf .leaf))
      (.node 78521163 19 30300 33600
        (.node 78512343 19 17700 17700 .leaf .leaf)
        (.leaf))))
  (.node 79780743 53 41850 41850
    (.node 78552705 2 43710 43710
      (.node 78539916 5 43350 42450
        (.node 78538803 18 43260 41160 .leaf .leaf)
        (.node 78552285 9 43260 41160 .leaf .leaf))
      (.node 79778985 220 6975 32525
        (.node 78556884 17 43260 41160 .leaf .leaf)
        (.leaf)))
    (.node 80246166 51 30750 36150
      (.node 80060946 57 30750 36150
        (.node 79928478 66 17850 12300 .leaf .leaf)
        (.node 80063151 34 43710 43710 .leaf .leaf))
      (.node 80263806 50 43710 43710
        (.node 80254986 55 38310 38310 .leaf .leaf)
        (.leaf))))

/-- Auxiliary def `witNode96`. -/
def witNode96 : WTree := .node 78164625 9 43710 43710 witSub94 witSub95
/-- Auxiliary def `witSub97`. -/
def witSub97 : WTree :=
  .node 80644500 304 30750 36150
  (.node 80473119 340 44790 44790
    (.node 80361105 208 3015 17015
      (.node 80289657 65 32970 14820
        (.node 80280837 71 42180 40980 .leaf .leaf)
        (.node 80316558 63 17850 12300 .leaf .leaf))
      (.node 80433591 35 30750 36150
        (.node 80362863 50 18090 26340 .leaf .leaf)
        (.node 80449026 52 44790 44790 .leaf .leaf)))
    (.node 80558583 47 14850 34050
      (.node 80556825 181 8955 24730
        (.node 80474877 76 11370 12270 .leaf .leaf)
        (.node 80558505 180 2475 24725 .leaf .leaf))
      (.node 80559807 166 8955 24730
        (.node 80559696 14 42450 43350 .leaf .leaf)
        (.leaf))))
  (.node 80674467 154 8990 25090
    (.node 80672151 22 34530 22830
      (.node 80646705 185 6830 32855
        (.node 80644578 78 30750 36150 .leaf .leaf)
        (.node 80646783 47 40980 42180 .leaf .leaf))
      (.node 80674356 13 43710 43710
        (.node 80672262 271 34530 22830 .leaf .leaf)
        (.leaf)))
    (.node 80707542 267 43710 43710
      (.node 80706318 61 43710 43710
        (.node 80706240 277 43710 43710 .leaf .leaf)
        (.node 80707431 18 43710 43710 .leaf .leaf))
      (.node 80829720 285 2140 16265
        (.node 80816280 337 31415 6790 .leaf .leaf)
        (.leaf))))

/-- Auxiliary def `witSub98`. -/
def witSub98 : WTree :=
  .node 80875122 267 43350 42450
  (.node 80847438 63 34050 14850
    (.node 80838618 75 38310 38310
      (.node 80836497 78 30120 33570
        (.node 80834739 337 38310 38310 .leaf .leaf)
        (.node 80838540 298 38310 38310 .leaf .leaf))
      (.node 80847360 296 44790 44790
        (.node 80845317 61 43080 41130 .leaf .leaf)
        (.leaf)))
    (.node 80866191 21 43350 42450
      (.node 80857482 268 30390 34890
        (.node 80857371 19 30390 34890 .leaf .leaf)
        (.node 80862459 321 44610 44610 .leaf .leaf))
      (.node 80875011 18 43350 42450
        (.node 80866302 270 43350 42450 .leaf .leaf)
        (.leaf))))
  (.node 80891538 58 34110 22410
    (.node 80883831 20 36150 30750
      (.node 80882640 280 36150 30750
        (.node 80880960 310 36150 30750 .leaf .leaf)
        (.node 80882718 64 36150 30750 .leaf .leaf))
      (.node 80891460 267 33945 14420
        (.node 80883942 269 36150 30750 .leaf .leaf)
        (.leaf)))
    (.node 80900358 63 11370 12270
      (.node 80892762 266 43710 43710
        (.node 80892651 17 43710 43710 .leaf .leaf)
        (.node 80900280 282 44790 44790 .leaf .leaf))
      (.node 80901582 268 21570 21570
        (.node 80901471 19 21570 21570 .leaf .leaf)
        (.leaf))))

/-- Auxiliary def `witNode99`. -/
def witNode99 : WTree := .node 80829798 64 12840 25590 witSub97 witSub98
/-- Auxiliary def `witNode100`. -/
def witNode100 : WTree := .node 80279079 331 39430 39430 witNode96 witNode99
/-- Auxiliary def `witSub101`. -/
def witSub101 : WTree :=
  .node 81044796 14 30750 36150
  (.node 81017145 169 2150 17525
    (.node 80946663 50 11610 26310
      (.node 80944905 208 8415 16990
        (.node 80944485 210 8415 16990 .leaf .leaf)
        (.node 80946585 207 1935 16985 .leaf .leaf))
      (.node 80947887 206 8955 24730
        (.node 80947776 15 42450 43350 .leaf .leaf)
        (.node 81010320 359 42450 43350 .leaf .leaf)))
    (.node 81030537 74 17850 12300
      (.node 81027960 319 43670 43645
        (.node 81017223 45 12900 26850 .leaf .leaf)
        (.node 81028779 333 44790 44790 .leaf .leaf))
      (.node 81032658 71 44790 44790
        (.node 81032580 293 44790 44790 .leaf .leaf)
        (.leaf))))
  (.node 81076680 278 30750 36150
    (.node 81060231 22 21570 21570
      (.node 81055302 330 1895 2945
        (.node 81044907 166 8630 17530 .leaf .leaf)
        (.node 81056499 318 44610 44610 .leaf .leaf))
      (.node 81075000 309 30750 36150
        (.node 81060342 271 21570 21570 .leaf .leaf)
        (.leaf)))
    (.node 81116700 36 44550 44400
      (.node 81077871 19 30750 36150
        (.node 81076758 62 30750 36150 .leaf .leaf)
        (.node 81077982 268 30750 36150 .leaf .leaf))
      (.node 81126051 206 9015 25990
        (.node 81125940 15 44610 44610 .leaf .leaf)
        (.leaf))))

/-- Auxiliary def `witSub102`. -/
def witSub102 : WTree :=
  .node 81263091 19 34530 22830
  (.node 81235518 64 34050 14850
    (.node 81226698 64 41820 40770
      (.node 81225186 44 36150 30750
        (.node 81209499 75 40740 40740 .leaf .leaf)
        (.node 81226620 285 36150 30750 .leaf .leaf))
      (.node 81235440 285 43710 43710
        (.node 81234006 44 43710 43710 .leaf .leaf)
        (.leaf)))
    (.node 81254382 268 42270 42270
      (.node 81253158 63 36150 30750
        (.node 81253080 279 36150 30750 .leaf .leaf)
        (.node 81254271 19 42270 42270 .leaf .leaf))
      (.node 81261978 63 43710 43710
        (.node 81261900 279 43710 43710 .leaf .leaf)
        (.leaf))))
  (.node 81313365 11 44610 44610
    (.node 81288801 274 43710 43710
      (.node 81284280 27 43710 43710
        (.node 81263202 268 34530 22830 .leaf .leaf)
        (.node 81284700 5 43710 43710 .leaf .leaf))
      (.node 81304125 32 44550 44400
        (.node 81288879 58 43710 43710 .leaf .leaf)
        (.leaf)))
    (.node 81332796 148 44725 44750
      (.node 81330585 26 44790 44790
        (.node 81313476 118 9015 25990 .leaf .leaf)
        (.node 81331005 4 44790 44790 .leaf .leaf))
      (.node 81335106 149 17055 17055
        (.node 81333426 150 17055 17055 .leaf .leaf)
        (.leaf))))

/-- Auxiliary def `witNode103`. -/
def witNode103 : WTree := .node 81209421 305 30750 36150 witSub101 witSub102
/-- Auxiliary def `witSub104`. -/
def witSub104 : WTree :=
  .node 81510288 256 41055 42830
  (.node 81445440 311 43710 43710
    (.node 81419226 46 43710 43710
      (.node 81396924 55 15060 34410
        (.node 81396846 229 2510 25085 .leaf .leaf)
        (.node 81417468 211 43645 43670 .leaf .leaf))
      (.node 81420738 69 43710 43710
        (.node 81420660 287 43710 43710 .leaf .leaf)
        (.leaf)))
    (.node 81448422 270 43710 43710
      (.node 81447198 65 43710 43710
        (.node 81447120 281 43710 43710 .leaf .leaf)
        (.node 81448311 21 43710 43710 .leaf .leaf))
      (.node 81509091 230 44115 44115
        (.node 81504780 35 44550 44400 .leaf .leaf)
        (.leaf))))
  (.node 81597579 69 11220 17670
    (.node 81593700 319 1870 8345
      (.node 81514131 166 9015 25990
        (.node 81514020 14 44610 44610 .leaf .leaf)
        (.node 81592881 316 44750 44725 .leaf .leaf))
      (.node 81597501 291 44790 44790
        (.node 81595458 70 11220 17670 .leaf .leaf)
        (.leaf)))
    (.node 81605958 68 30750 36150
      (.node 81604446 45 30750 36150
        (.node 81602688 210 30685 36110 .leaf .leaf)
        (.node 81605880 286 30750 36150 .leaf .leaf))
      (.node 81611508 208 44725 44750
        (.node 81611340 309 44750 44725 .leaf .leaf)
        (.leaf))))

/-- Auxiliary def `witSub105`. -/
def witSub105 : WTree :=
  .node 81642351 19 44790 44790
  (.node 81633531 20 30750 36150
    (.node 81630660 310 30750 36150
      (.node 81614700 284 44790 44790
        (.node 81613266 43 44790 44790 .leaf .leaf)
        (.node 81614778 67 44790 44790 .leaf .leaf))
      (.node 81632418 64 30750 36150
        (.node 81632340 280 30750 36150 .leaf .leaf)
        (.leaf)))
    (.node 81639480 309 44790 44790
      (.node 81638682 311 1870 8345
        (.node 81633642 269 30750 36150 .leaf .leaf)
        (.node 81639060 310 8350 8350 .leaf .leaf))
      (.node 81641238 62 44790 44790
        (.node 81641160 278 44790 44790 .leaf .leaf)
        (.leaf))))
  (.node 81659319 59 44790 44790
    (.node 81656931 150 44725 44750
      (.node 81654720 28 44790 44790
        (.node 81642462 268 44790 44790 .leaf .leaf)
        (.node 81655140 6 44790 44790 .leaf .leaf))
      (.node 81659241 275 44790 44790
        (.node 81657561 307 44790 44790 .leaf .leaf)
        (.leaf)))
    (.node 82204674 165 3655 19805
      (.node 82195854 146 39475 41800
        (.node 82107606 4 42450 43350 .leaf .leaf)
        (.node 82204548 258 40840 39590 .leaf .leaf))
      (.node 82246080 15 43350 42450
        (.node 82242348 210 24820 16695 .leaf .leaf)
        (.leaf))))

/-- Auxiliary def `witNode106`. -/
def witNode106 : WTree := .node 81613098 62 44760 44760 witSub104 witSub105
/-- Auxiliary def `witNode107`. -/
def witNode107 : WTree := .node 81335184 40 18090 26340 witNode103 witNode106
/-- Auxiliary def `witNode108`. -/
def witNode108 : WTree := .node 80944107 211 1935 16985 witNode100 witNode107
/-- Auxiliary def `witSub109`. -/
def witSub109 : WTree :=
  .node 82392072 39 41820 40770
  (.node 82259988 242 14380 31605
    (.node 82255011 166 8980 23830
      (.node 82251168 170 43000 39800
        (.node 82249971 230 42820 39795 .leaf .leaf)
        (.node 82254900 14 43350 42450 .leaf .leaf))
      (.node 82257657 118 8980 23830
        (.node 82257546 11 43350 42450 .leaf .leaf)
        (.node 82258917 204 3835 26285 .leaf .leaf)))
    (.node 82376307 234 6790 31415
      (.node 82292826 11 42270 42270
        (.node 82283586 32 41820 40770 .leaf .leaf)
        (.node 82292937 118 8950 23650 .leaf .leaf))
      (.node 82390314 146 6970 31445
        (.node 82376385 55 40740 40740 .leaf .leaf)
        (.leaf))))
  (.node 82418286 181 8950 23650
    (.node 82400892 38 43710 43710
      (.node 82393584 45 41820 40770
        (.node 82393506 190 41530 39255 .leaf .leaf)
        (.node 82399134 200 42925 42375 .leaf .leaf))
      (.node 82402404 51 18060 25260
        (.node 82402326 212 3010 15935 .leaf .leaf)
        (.leaf)))
    (.node 82421268 166 8950 23650
      (.node 82420044 47 14820 32970
        (.node 82419966 180 2470 23645 .leaf .leaf)
        (.node 82421157 14 42270 42270 .leaf .leaf))
      (.node 82428786 207 1930 15905
        (.node 82427106 208 8410 15910 .leaf .leaf)
        (.leaf))))

/-- Auxiliary def `witSub110`. -/
def witSub110 : WTree :=
  .node 84003318 70 17910 19860
  (.node 82455687 149 17050 15975
    (.node 82451586 4 43710 43710
      (.node 82430088 206 8950 23650
        (.node 82429977 15 42270 42270 .leaf .leaf)
        (.node 82451166 26 43710 43710 .leaf .leaf))
      (.node 82454007 150 17050 15975
        (.node 82453377 148 43645 43670 .leaf .leaf)
        (.leaf)))
    (.node 83992740 331 6975 32525
      (.node 83973966 220 39475 41800
        (.node 82455765 40 18060 25260 .leaf .leaf)
        (.node 83982786 258 5815 21065 .leaf .leaf))
      (.node 84001560 317 2985 10535
        (.node 83994498 72 41850 41850 .leaf .leaf)
        (.leaf))))
  (.node 84168699 344 38310 38310
    (.node 84135786 55 30750 36150
      (.node 84010380 330 44790 44790
        (.node 84009687 230 3835 26285 .leaf .leaf)
        (.node 84012138 79 26310 11610 .leaf .leaf))
      (.node 84153426 52 43710 43710
        (.node 84144606 57 38310 38310 .leaf .leaf)
        (.leaf)))
    (.node 84204420 311 44750 44725
      (.node 84177519 340 2945 1895
        (.node 84170457 77 17670 11220 .leaf .leaf)
        (.node 84179277 76 17670 11220 .leaf .leaf))
      (.node 84233274 131 37675 37875
        (.node 84206178 65 44760 44760 .leaf .leaf)
        (.leaf))))

/-- Auxiliary def `witNode111`. -/
def witNode111 : WTree := .node 82428864 50 11580 25230 witSub109 witSub110
/-- Auxiliary def `witSub112`. -/
def witSub112 : WTree :=
  .node 84719340 302 30750 36150
  (.node 84391398 64 38280 38280
    (.node 84370866 256 32275 30100
      (.node 84353919 321 4385 2285
        (.node 84341292 35 38310 38310 .leaf .leaf)
        (.node 84355677 69 26310 11610 .leaf .leaf))
      (.node 84373317 70 19830 11430
        (.node 84371559 318 3305 2105 .leaf .leaf)
        (.node 84389640 310 38270 38245 .leaf .leaf)))
    (.node 84558537 66 19830 11430
      (.node 84526512 34 44790 44790
        (.node 84523866 50 44790 44790 .leaf .leaf)
        (.node 84549717 65 26310 11610 .leaf .leaf))
      (.node 84705900 344 8525 2050
        (.node 84576618 63 44760 44760 .leaf .leaf)
        (.leaf))))
  (.node 84733179 335 44790 44790
    (.node 84728160 300 38310 38310
      (.node 84724359 339 38310 38310
        (.node 84719418 69 44550 44400 .leaf .leaf)
        (.node 84726117 74 12270 11370 .leaf .leaf))
      (.node 84732360 317 43670 43645
        (.node 84728238 71 12270 11370 .leaf .leaf)
        (.leaf)))
    (.node 84746991 21 44610 44610
      (.node 84736980 295 44790 44790
        (.node 84734937 74 11190 11190 .leaf .leaf)
        (.node 84737058 73 44790 44790 .leaf .leaf))
      (.node 84752079 319 44610 44610
        (.node 84747102 270 44610 44610 .leaf .leaf)
        (.leaf))))

/-- Auxiliary def `witSub113`. -/
def witSub113 : WTree :=
  .node 84782382 268 43710 43710
  (.node 84772338 63 29670 29670
    (.node 84764631 22 20490 20490
      (.node 84759702 330 1865 1865
        (.node 84755922 271 26970 20670 .leaf .leaf)
        (.node 84760899 323 38130 38130 .leaf .leaf))
      (.node 84772260 279 29670 29670
        (.node 84764742 271 20490 20490 .leaf .leaf)
        (.leaf)))
    (.node 84781080 278 43710 43710
      (.node 84773562 268 42450 43350
        (.node 84773451 19 42450 43350 .leaf .leaf)
        (.node 84779400 309 43710 43710 .leaf .leaf))
      (.node 84782271 19 43710 43710
        (.node 84781158 62 43710 43710 .leaf .leaf)
        (.leaf))))
  (.node 84791202 270 44790 44790
    (.node 84789900 281 44790 44790
      (.node 84787800 314 44750 44725
        (.node 84787422 328 44790 44790 .leaf .leaf)
        (.node 84788220 311 44790 44790 .leaf .leaf))
      (.node 84791091 21 44790 44790
        (.node 84789978 65 44790 44790 .leaf .leaf)
        (.leaf)))
    (.node 84911337 62 38070 37920
      (.node 84829017 6 38130 38130
        (.node 84827904 19 38070 37920 .leaf .leaf)
        (.node 84900066 181 37675 37875 .leaf .leaf))
      (.node 84913458 67 38070 37920
        (.node 84913380 292 38310 38310 .leaf .leaf)
        (.leaf))))

/-- Auxiliary def `witNode114`. -/
def witNode114 : WTree := .node 84755811 22 26970 20670 witSub112 witSub113
/-- Auxiliary def `witNode115`. -/
def witNode115 : WTree := .node 84329826 51 38310 38310 witNode111 witNode114
/-- Auxiliary def `witSub116`. -/
def witSub116 : WTree :=
  .node 84975120 280 38310 38310
  (.node 84952497 14 38310 38310
    (.node 84928977 70 12270 11370
      (.node 84926526 170 3655 19805
        (.node 84924924 51 37920 38070 .leaf .leaf)
        (.node 84927219 323 8525 2050 .leaf .leaf))
      (.node 84941031 19 38130 38130
        (.node 84937299 310 24725 2475 .leaf .leaf)
        (.node 84941142 268 38130 38130 .leaf .leaf)))
    (.node 84972642 314 1905 10505
      (.node 84953868 242 32275 30100
        (.node 84952608 166 8840 19690 .leaf .leaf)
        (.node 84954939 316 38130 38130 .leaf .leaf))
      (.node 84973440 310 38310 38310
        (.node 84973020 313 21930 29130 .leaf .leaf)
        (.leaf))))
  (.node 85107420 279 2045 2045
    (.node 85021944 18 44550 44400
      (.node 84976311 20 38310 38310
        (.node 84975198 64 38310 38310 .leaf .leaf)
        (.node 84976422 269 38310 38310 .leaf .leaf))
      (.node 85105377 61 44550 44400
        (.node 85023057 5 44610 44610 .leaf .leaf)
        (.leaf)))
    (.node 85114197 66 12270 11370
      (.node 85110066 225 39800 43000
        (.node 85107498 62 12270 11370 .leaf .leaf)
        (.node 85110144 50 44400 44550 .leaf .leaf))
      (.node 85135182 267 44610 44610
        (.node 85135071 18 44610 44610 .leaf .leaf)
        (.leaf))))

/-- Auxiliary def `witSub117`. -/
def witSub117 : WTree :=
  .node 85298268 210 29605 29630
  (.node 85205868 256 33495 29870
    (.node 85161531 19 26970 20670
      (.node 85160340 279 44790 44790
        (.node 85137828 154 9020 26170 .leaf .leaf)
        (.node 85160418 63 44790 44790 .leaf .leaf))
      (.node 85200360 35 38070 37920
        (.node 85161642 268 26970 20670 .leaf .leaf)
        (.leaf)))
    (.node 85291038 70 11190 11190
      (.node 85209711 166 8835 19510
        (.node 85209600 14 38130 38130 .leaf .leaf)
        (.node 85289280 319 1865 1865 .leaf .leaf))
      (.node 85293159 69 11190 11190
        (.node 85293081 291 38310 38310 .leaf .leaf)
        (.leaf))))
  (.node 85317666 43 38310 38310
    (.node 85315740 309 38270 38245
      (.node 85301460 286 29670 29670
        (.node 85300026 45 29670 29670 .leaf .leaf)
        (.node 85301538 68 29670 29670 .leaf .leaf))
      (.node 85317498 62 38280 38280
        (.node 85315908 208 38245 38270 .leaf .leaf)
        (.leaf)))
    (.node 85327920 280 29670 29670
      (.node 85319178 67 38310 38310
        (.node 85319100 284 38310 38310 .leaf .leaf)
        (.node 85326240 310 29670 29670 .leaf .leaf))
      (.node 85329111 20 29670 29670
        (.node 85327998 64 29670 29670 .leaf .leaf)
        (.leaf))))

/-- Auxiliary def `witNode118`. -/
def witNode118 : WTree := .node 85137717 13 44790 44790 witSub116 witSub117
/-- Auxiliary def `witSub119`. -/
def witSub119 : WTree :=
  .node 85394400 34 44550 44400
  (.node 85346862 268 38310 38310
    (.node 85345560 278 38310 38310
      (.node 85343460 310 8345 1870
        (.node 85343082 311 1865 1865 .leaf .leaf)
        (.node 85343880 309 38310 38310 .leaf .leaf))
      (.node 85346751 19 38310 38310
        (.node 85345638 62 38310 38310 .leaf .leaf)
        (.leaf)))
    (.node 85361961 307 38310 38310
      (.node 85359540 6 38310 38310
        (.node 85359120 28 38310 38310 .leaf .leaf)
        (.node 85361331 150 38245 38270 .leaf .leaf))
      (.node 85363719 59 38310 38310
        (.node 85363641 275 38310 38310 .leaf .leaf)
        (.leaf))))
  (.node 85495500 288 43710 43710
    (.node 85487121 290 44790 44790
      (.node 85403751 154 9015 25990
        (.node 85403640 13 44610 44610 .leaf .leaf)
        (.node 85485078 66 11190 11190 .leaf .leaf))
      (.node 85494066 47 43710 43710
        (.node 85487199 65 11190 11190 .leaf .leaf)
        (.leaf)))
    (.node 85504320 282 2945 1895
      (.node 85502718 61 44760 44760
        (.node 85495578 64 17670 11220 .leaf .leaf)
        (.node 85502886 42 44790 44790 .leaf .leaf))
      (.node 85521960 282 43710 43710
        (.node 85504398 62 17670 11220 .leaf .leaf)
        (.leaf))))

/-- Auxiliary def `witSub120`. -/
def witSub120 : WTree :=
  .node 85599906 9 44550 44400
  (.node 85544340 27 44790 44790
    (.node 85530858 61 44790 44790
      (.node 85523262 268 20490 20490
        (.node 85523151 19 20490 20490 .leaf .leaf)
        (.node 85530780 277 44790 44790 .leaf .leaf))
      (.node 85532082 267 44790 44790
        (.node 85531971 18 44790 44790 .leaf .leaf)
        (.leaf)))
    (.node 85582266 30 44790 44790
      (.node 85548861 274 44790 44790
        (.node 85544760 5 44790 44790 .leaf .leaf)
        (.node 85548939 58 44790 44790 .leaf .leaf))
      (.node 85591617 94 44300 44300
        (.node 85591506 9 44790 44790 .leaf .leaf)
        (.leaf))))
  (.node 85688106 40 44790 44790
    (.node 85675065 40 44400 44550
      (.node 85604505 17 44550 44400
        (.node 85600326 2 44790 44790 .leaf .leaf)
        (.node 85674987 154 44120 44295 .leaf .leaf))
      (.node 85687938 58 25260 18060
        (.node 85679118 60 26340 18090 .leaf .leaf)
        (.leaf)))
    (.node 85716078 58 26340 18090
      (.node 85689618 59 26340 18090
        (.node 85689540 268 26170 9020 .leaf .leaf)
        (.node 85716000 267 26170 9020 .leaf .leaf))
      (.node 85717302 266 44790 44790
        (.node 85717191 17 44790 44790 .leaf .leaf)
        (.leaf))))

/-- Auxiliary def `witNode121`. -/
def witNode121 : WTree := .node 85522038 63 11190 11190 witSub119 witSub120
/-- Auxiliary def `witNode122`. -/
def witNode122 : WTree := .node 85329222 269 29670 29670 witNode118 witNode121
/-- Auxiliary def `witNode123`. -/
def witNode123 : WTree := .node 84924846 244 32240 30040 witNode115 witNode122
/-- Auxiliary def `witNode124`. -/
def witNode124 : WTree := .node 82246191 206 8980 23830 witNode108 witNode123
/-- Auxiliary def `witNode125`. -/
def witNode125 : WTree := .node 77430471 154 8835 19510 witNode93 witNode124
/-- Auxiliary def `witNode126`. -/
def witNode126 : WTree := .node 69193599 320 44610 44610 witNode62 witNode125

/-- Auxiliary def `witnessBST1815`. -/
def witnessBST1815 : WTree := witNode126

end Marcus62

end

end Papers.marcus_m6k2_all_rank
