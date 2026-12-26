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



/-!
# WitnessBSTPart1
-/
namespace Papers.marcus_m6k2_all_rank

@[expose] public section

/- Balanced BST of all `1,815` exact `S_6` witness permutations into `pureOrbs397Tree`. -/


namespace Marcus62

/-- Auxiliary inductive `WTree`. -/
inductive WTree where
  | leaf : WTree
  | node : Nat → Nat → Nat → Nat → WTree → WTree → WTree

/-- Auxiliary def `WTree`. -/
def WTree.lookup (key : Nat) : WTree → Option (Nat × Nat × Nat)
  | .leaf => none
  | .node k oid pc qc l r =>
      if key < k then l.lookup key
      else if k < key then r.lookup key
      else some (oid, pc, qc)

/-- Auxiliary def `witSub0`. -/
def witSub0 : WTree :=
  .node 9177715 108 23010 35610
  (.node 8945686 89 22830 34530
    (.node 8799715 87 43710 43710
      (.node 8790915 8 36150 30750
        (.node 8790895 85 36150 30750 .leaf .leaf)
        (.node 8791026 86 8780 12130 .leaf .leaf))
      (.node 8799846 107 8990 25090
        (.node 8799735 10 43710 43710 .leaf .leaf)
        (.node 8848645 197 20670 26970 .leaf .leaf)))
    (.node 8993775 3 43350 42450
      (.node 8945817 138 8410 15910
        (.node 8945706 12 22830 34530 .leaf .leaf)
        (.node 8976135 1 42450 43350 .leaf .leaf))
      (.node 9170175 3 44610 44610
        (.node 9130485 4 27150 27150 .leaf .leaf)
        (.leaf))))
  (.node 9265038 122 24730 8955
    (.node 9180366 109 3835 26285
      (.node 9178995 10 44790 44790
        (.node 9178975 87 44790 44790 .leaf .leaf)
        (.node 9179106 107 9020 26170 .leaf .leaf))
      (.node 9264912 137 8530 8530
        (.node 9181437 112 8415 16990 .leaf .leaf)
        (.leaf)))
    (.node 9315375 118 8530 8530
      (.node 9311532 124 24730 8955
        (.node 9310335 135 23650 8950 .leaf .leaf)
        (.node 9315264 11 27150 27150 .leaf .leaf))
      (.node 10886154 164 35225 7400
        (.node 10746798 113 31735 22360 .leaf .leaf)
        (.leaf))))

/-- Auxiliary def `witSub1`. -/
def witSub1 : WTree :=
  .node 11905053 144 8415 16990
  (.node 11837784 9 36150 30750
    (.node 11723124 11 34890 30390
      (.node 11718195 135 31425 14350
        (.node 11080194 199 3655 19805 .leaf .leaf)
        (.node 11719392 131 8745 11770 .leaf .leaf))
      (.node 11803308 171 35225 7400
        (.node 11723235 118 8745 11770 .leaf .leaf)
        (.leaf)))
    (.node 11862480 13 35610 23010
      (.node 11853660 14 29130 21930
        (.node 11837895 94 35240 15140 .leaf .leaf)
        (.node 11853771 166 8585 3310 .leaf .leaf))
      (.node 11904964 142 23010 35610
        (.node 11862591 154 8765 4390 .leaf .leaf)
        (.leaf))))
  (.node 12038880 13 29130 21930
    (.node 11950639 205 26970 20670
      (.node 11908785 12 23010 35610
        (.node 11908765 89 23010 35610 .leaf .leaf)
        (.node 11908896 138 8415 16990 .leaf .leaf))
      (.node 11997348 243 11825 3525
        (.node 11988528 173 28745 6320 .leaf .leaf)
        (.leaf)))
    (.node 12048940 114 35225 7400
      (.node 12041085 11 29130 21930
        (.node 12038991 154 8585 3310 .leaf .leaf)
        (.node 12041196 118 8585 3310 .leaf .leaf))
      (.node 12052699 176 21930 29130
        (.node 12051591 254 35225 7400 .leaf .leaf)
        (.leaf))))

/-- Auxiliary def `witNode2`. -/
def witNode2 : WTree := .node 10932459 117 3835 26285 witSub0 witSub1
/-- Auxiliary def `witSub3`. -/
def witSub3 : WTree :=
  .node 12244386 11 35610 23010
  (.node 12229188 170 35225 7400
    (.node 12094446 4 34890 30390
      (.node 12056520 16 35610 23010
        (.node 12056500 93 35610 23010 .leaf .leaf)
        (.node 12056631 214 8765 4390 .leaf .leaf))
      (.node 12191388 240 32525 6975
        (.node 12182694 165 3835 26285 .leaf .leaf)
        (.node 12191514 146 31735 22360 .leaf .leaf)))
    (.node 12238008 210 24785 3735
      (.node 12233031 166 8765 4390
        (.node 12232920 14 35610 23010 .leaf .leaf)
        (.node 12236811 253 35225 7400 .leaf .leaf))
      (.node 12241851 206 8765 4390
        (.node 12241740 15 35610 23010 .leaf .leaf)
        (.leaf))))
  (.node 12689335 85 43710 43710
    (.node 12680515 87 36150 30750
      (.node 12245757 204 3655 19805
        (.node 12244497 118 8765 4390 .leaf .leaf)
        (.node 12246828 242 13085 5685 .leaf .leaf))
      (.node 12680646 107 8780 12130
        (.node 12680535 10 36150 30750 .leaf .leaf)
        (.leaf)))
    (.node 12835306 89 30390 34890
      (.node 12689466 86 8990 25090
        (.node 12689355 8 43710 43710 .leaf .leaf)
        (.node 12729445 197 27150 27150 .leaf .leaf))
      (.node 12835437 138 8620 16270
        (.node 12835326 12 30390 34890 .leaf .leaf)
        (.leaf))))

/-- Auxiliary def `witSub4`. -/
def witSub4 : WTree :=
  .node 13261795 102 44790 44790
  (.node 13167609 14 17700 17700
    (.node 13081614 9 18060 25260
      (.node 13077015 8 43260 41160
        (.node 13050975 3 30390 34890 .leaf .leaf)
        (.node 13077435 1 43710 43710 .leaf .leaf))
      (.node 13166097 12 30300 33600
        (.node 13134534 11 12840 25590 .leaf .leaf)
        (.leaf)))
    (.node 13244995 87 30750 36150
      (.node 13195182 4 20670 26970
        (.node 13194069 13 11220 17670 .leaf .leaf)
        (.node 13235775 31 30750 36150 .leaf .leaf))
      (.node 13245126 107 8630 17530
        (.node 13245015 10 30750 36150 .leaf .leaf)
        (.leaf))))
  (.node 13328496 111 2150 17525
    (.node 13265076 105 17055 17055
      (.node 13262655 3 44790 44790
        (.node 13262235 25 44790 44790 .leaf .leaf)
        (.node 13264446 103 3015 17015 .leaf .leaf))
      (.node 13266834 30 18090 26340
        (.node 13266756 104 17055 17055 .leaf .leaf)
        (.leaf)))
    (.node 13352310 126 2950 8375
      (.node 13349118 116 2950 8375
        (.node 13328574 32 12900 26850 .leaf .leaf)
        (.node 13350876 33 17700 17700 .leaf .leaf))
      (.node 13377090 121 8350 8350
        (.node 13352388 35 17700 17700 .leaf .leaf)
        (.leaf))))

/-- Auxiliary def `witNode5`. -/
def witNode5 : WTree := .node 13041735 10 30300 33600 witSub3 witSub4
/-- Auxiliary def `witNode6`. -/
def witNode6 : WTree := .node 12052788 241 11825 3525 witNode2 witNode5
/-- Auxiliary def `witSub7`. -/
def witSub7 : WTree :=
  .node 15502704 44 34050 14850
  (.node 15416190 95 33945 14420
    (.node 14903196 32 36150 30750
      (.node 13379961 11 20670 26970
        (.node 13378848 34 11220 17670 .leaf .leaf)
        (.node 13380072 118 8350 8350 .leaf .leaf))
      (.node 15104292 49 29670 29670
        (.node 14919072 38 34050 14850 .leaf .leaf)
        (.node 15106497 33 30750 36150 .leaf .leaf)))
    (.node 15486750 130 2300 12125
      (.node 15417381 9 34890 30390
        (.node 15416268 27 34110 22410 .leaf .leaf)
        (.node 15417492 94 33945 14420 .leaf .leaf))
      (.node 15502626 185 31595 6820
        (.node 15486828 36 33240 22740 .leaf .leaf)
        (.leaf))))
  (.node 15555624 44 11370 12270
    (.node 15530388 154 8735 4210
      (.node 15514512 118 8780 12130
        (.node 15514401 11 36150 30750 .leaf .leaf)
        (.node 15530277 13 34530 22830 .leaf .leaf))
      (.node 15555546 167 1895 2945
        (.node 15553866 168 8375 2950 .leaf .leaf)
        (.leaf)))
    (.node 15601851 120 1895 2945
      (.node 15556848 166 8375 2950
        (.node 15556737 14 21570 21570 .leaf .leaf)
        (.node 15600171 121 8375 2950 .leaf .leaf))
      (.node 15603042 11 21570 21570
        (.node 15601929 34 11370 12270 .leaf .leaf)
        (.leaf))))

/-- Auxiliary def `witSub8`. -/
def witSub8 : WTree :=
  .node 15747906 157 8375 2950
  (.node 15715477 93 34530 22830
    (.node 15687924 57 17850 12300
      (.node 15646576 203 17735 4310
        (.node 15627697 205 20490 20490 .leaf .leaf)
        (.node 15687846 247 2975 2975 .leaf .leaf))
      (.node 15690129 39 12900 26850
        (.node 15690051 143 2150 17525 .leaf .leaf)
        (.leaf)))
    (.node 15717702 12 30750 36150
      (.node 15715608 214 8735 4210
        (.node 15715497 16 34530 22830 .leaf .leaf)
        (.node 15717682 89 30750 36150 .leaf .leaf))
      (.node 15747817 155 30750 36150
        (.node 15717813 138 8630 17530 .leaf .leaf)
        (.leaf))))
  (.node 16169397 118 8735 4210
    (.node 15750888 154 8375 2950
      (.node 15749664 42 11370 12270
        (.node 15749586 156 1895 2945 .leaf .leaf)
        (.node 15750777 13 21570 21570 .leaf .leaf))
      (.node 16169286 11 34530 22830
        (.node 16160046 32 34050 14850 .leaf .leaf)
        (.leaf)))
    (.node 16268532 38 36150 30750
      (.node 16252845 55 32970 14820
        (.node 16252767 234 5495 5495 .leaf .leaf)
        (.node 16266774 200 35185 22935 .leaf .leaf))
      (.node 16270044 51 17850 12300
        (.node 16269966 212 2975 2975 .leaf .leaf)
        (.leaf))))

/-- Auxiliary def `witNode9`. -/
def witNode9 : WTree := .node 15603153 118 8375 2950 witSub7 witSub8
/-- Auxiliary def `witSub10`. -/
def witSub10 : WTree :=
  .node 16327626 26 36150 30750
  (.node 16297617 15 34530 22830
    (.node 16294746 208 8375 2950
      (.node 16278786 190 33755 6855
        (.node 16277352 39 34050 14850 .leaf .leaf)
        (.node 16278864 45 34050 14850 .leaf .leaf))
      (.node 16296504 50 11370 12270
        (.node 16296426 207 1895 2945 .leaf .leaf)
        (.leaf)))
    (.node 16305324 47 13530 13530
      (.node 16303566 181 8735 4210
        (.node 16297728 206 8735 4210 .leaf .leaf)
        (.node 16305246 180 2255 4205 .leaf .leaf))
      (.node 16306548 166 8735 4210
        (.node 16306437 14 34530 22830 .leaf .leaf)
        (.leaf))))
  (.node 16771735 108 21930 29130
    (.node 16332147 149 17015 3015
      (.node 16329837 148 36085 30710
        (.node 16328046 4 36150 30750 .leaf .leaf)
        (.node 16330467 150 17015 3015 .leaf .leaf))
      (.node 16755375 3 38130 38130
        (.node 16332225 40 17850 12300 .leaf .leaf)
        (.leaf)))
    (.node 16774386 109 3655 19805
      (.node 16773015 10 38310 38310
        (.node 16772995 87 38310 38310 .leaf .leaf)
        (.node 16773126 107 8840 19690 .leaf .leaf))
      (.node 16859499 122 24725 2475
        (.node 16775457 112 8385 10510 .leaf .leaf)
        (.leaf))))

/-- Auxiliary def `witSub11`. -/
def witSub11 : WTree :=
  .node 17024076 111 2120 11045
  (.node 16966195 102 38310 38310
    (.node 16940575 87 29670 29670
      (.node 16909836 118 8525 2050
        (.node 16909725 11 26970 20670 .leaf .leaf)
        (.node 16931355 31 29670 29670 .leaf .leaf))
      (.node 16940706 107 8600 11050
        (.node 16940595 10 29670 29670 .leaf .leaf)
        (.leaf)))
    (.node 16969476 105 17025 10575
      (.node 16967055 3 38310 38310
        (.node 16966635 25 38310 38310 .leaf .leaf)
        (.node 16968846 103 2985 10535 .leaf .leaf))
      (.node 16971234 30 17910 19860
        (.node 16971156 104 17025 10575 .leaf .leaf)
        (.leaf))))
  (.node 17083611 120 1865 1865
    (.node 17057151 126 2945 1895
      (.node 17053959 116 2945 1895
        (.node 17024154 32 12720 20370 .leaf .leaf)
        (.node 17055717 33 17670 11220 .leaf .leaf))
      (.node 17081931 121 8345 1870
        (.node 17057229 35 17670 11220 .leaf .leaf)
        (.leaf)))
    (.node 17319435 25 26340 18090
      (.node 17084802 11 20490 20490
        (.node 17083689 34 11190 11190 .leaf .leaf)
        (.node 17084913 118 8345 1870 .leaf .leaf))
      (.node 17328675 8 44790 44790
        (.node 17328655 85 44790 44790 .leaf .leaf)
        (.leaf))))

/-- Auxiliary def `witNode12`. -/
def witNode12 : WTree := .node 16905993 124 24725 2475 witSub10 witSub11
/-- Auxiliary def `witNode13`. -/
def witNode13 : WTree := .node 16275594 146 5675 5525 witNode9 witNode12
/-- Auxiliary def `witNode14`. -/
def witNode14 : WTree := .node 13378770 120 1870 8345 witNode6 witNode13
/-- Auxiliary def `witSub15`. -/
def witSub15 : WTree :=
  .node 17426787 28 26340 18090
  (.node 17413836 91 3310 8585
    (.node 17337495 1 44790 44790
      (.node 17331117 91 8350 8350
        (.node 17330046 88 3310 8585 .leaf .leaf)
        (.node 17337075 8 44550 44400 .leaf .leaf))
      (.node 17412156 90 2050 8525
        (.node 17341674 9 18090 26340 .leaf .leaf)
        (.node 17412234 26 12300 17850 .leaf .leaf)))
    (.node 17425107 27 25260 18060
      (.node 17416287 29 26340 18090
        (.node 17414529 99 26170 9020 .leaf .leaf)
        (.node 17423517 92 23830 8980 .leaf .leaf))
      (.node 17426709 96 26170 9020
        (.node 17425275 26 26340 18090 .leaf .leaf)
        (.leaf))))
  (.node 18525156 112 3655 19805
    (.node 17453247 27 26340 18090
      (.node 17451069 97 19690 8840
        (.node 17450691 98 26170 9020 .leaf .leaf)
        (.node 17453169 95 26170 9020 .leaf .leaf))
      (.node 17454471 94 26170 9020
        (.node 17454360 9 27150 27150 .leaf .leaf)
        (.leaf)))
    (.node 18656385 236 23645 2470
      (.node 18527607 37 17910 19860
        (.node 18525849 132 2985 10535 .leaf .leaf)
        (.node 18637611 201 4385 2285 .leaf .leaf))
      (.node 18719889 121 2985 10535
        (.node 18658143 53 25230 11580 .leaf .leaf)
        (.leaf))))

/-- Auxiliary def `witSub16`. -/
def witSub16 : WTree :=
  .node 19240263 47 19830 11430
  (.node 19190157 33 38310 38310
    (.node 18834102 56 17670 11220
      (.node 18808251 49 36150 30750
        (.node 18783555 32 29670 29670 .leaf .leaf)
        (.node 18832344 231 2945 1895 .leaf .leaf))
      (.node 19178691 38 26310 11610
        (.node 19082139 129 32275 30100 .leaf .leaf)
        (.leaf)))
    (.node 19220424 183 3305 2105
      (.node 19204542 46 26310 11610
        (.node 19202784 187 4385 2285 .leaf .leaf)
        (.node 19219731 141 3305 2105 .leaf .leaf))
      (.node 19238505 181 3305 2105
        (.node 19222182 48 19830 11430 .leaf .leaf)
        (.leaf))))
  (.node 19306560 11 21930 29130
    (.node 19303689 121 8385 10510
      (.node 19302891 125 1905 10505
        (.node 19300240 115 38270 38245 .leaf .leaf)
        (.node 19303269 124 8385 10510 .leaf .leaf))
      (.node 19305447 34 11430 19830
        (.node 19305369 120 1905 10505 .leaf .leaf)
        (.leaf)))
    (.node 19367187 35 12720 20370
      (.node 19350955 222 38310 38310
        (.node 19306671 118 8385 10510 .leaf .leaf)
        (.node 19367109 123 2120 11045 .leaf .leaf))
      (.node 19389762 54 12270 11370
        (.node 19388004 224 1865 1865 .leaf .leaf)
        (.leaf))))

/-- Auxiliary def `witNode17`. -/
def witNode17 : WTree := .node 18721647 34 17910 19860 witSub15 witSub16
/-- Auxiliary def `witSub18`. -/
def witSub18 : WTree :=
  .node 19677882 4 21930 29130
  (.node 19419567 214 8525 2050
    (.node 19415635 175 34890 30390
      (.node 19394760 11 29670 29670
        (.node 19391883 52 12270 11370 .leaf .leaf)
        (.node 19394871 118 8600 11050 .leaf .leaf))
      (.node 19419436 93 26970 20670
        (.node 19415724 216 8345 1870 .leaf .leaf)
        (.node 19419456 16 26970 20670 .leaf .leaf)))
    (.node 19437096 15 26970 20670
      (.node 19435905 207 1865 1865
        (.node 19434225 208 8345 1870 .leaf .leaf)
        (.node 19435983 50 11190 11190 .leaf .leaf))
      (.node 19676769 13 11430 19830
        (.node 19437207 206 8525 2050 .leaf .leaf)
        (.leaf))))
  (.node 19775391 144 3655 19805
    (.node 19762323 43 12270 11370
      (.node 19760202 42 25230 11580
        (.node 19748931 158 24725 2475 .leaf .leaf)
        (.node 19762245 159 2045 2045 .leaf .leaf))
      (.node 19773789 38 12270 11370
        (.node 19773711 140 2045 2045 .leaf .leaf)
        (.leaf)))
    (.node 19789896 13 26970 20670
      (.node 19777842 48 12270 11370
        (.node 19776084 189 8525 2050 .leaf .leaf)
        (.node 19786164 160 24725 2475 .leaf .leaf))
      (.node 19800082 110 38270 38245
        (.node 19790007 154 8525 2050 .leaf .leaf)
        (.leaf))))

/-- Auxiliary def `witSub19`. -/
def witSub19 : WTree :=
  .node 20054644 139 38130 38130
  (.node 19821885 170 24725 2475
    (.node 19803715 174 34890 30390
      (.node 19801473 138 8840 19690
        (.node 19801362 12 38310 38310 .leaf .leaf)
        (.node 19802733 177 23645 2470 .leaf .leaf))
      (.node 19821507 192 23645 2470
        (.node 19803804 179 8525 2050 .leaf .leaf)
        (.leaf)))
    (.node 19825176 14 26970 20670
      (.node 19823985 180 2045 2045
        (.node 19822305 181 8525 2050 .leaf .leaf)
        (.node 19824063 47 12270 11370 .leaf .leaf))
      (.node 20049225 33 38070 37920
        (.node 19825287 166 8525 2050 .leaf .leaf)
        (.leaf))))
  (.node 20141946 178 1865 1865
    (.node 20058576 138 8835 19510
      (.node 20058445 89 38130 38130
        (.node 20054733 141 8345 1870 .leaf .leaf)
        (.node 20058465 12 38130 38130 .leaf .leaf))
      (.node 20139903 48 11190 11190
        (.node 20138145 184 1865 1865 .leaf .leaf)
        (.leaf)))
    (.node 20150325 172 2945 1895
      (.node 20147133 164 2945 1895
        (.node 20142024 46 11190 11190 .leaf .leaf)
        (.node 20148891 39 29670 29670 .leaf .leaf))
      (.node 20164605 157 2945 1895
        (.node 20150403 45 17670 11220 .leaf .leaf)
        (.leaf))))

/-- Auxiliary def `witNode20`. -/
def witNode20 : WTree := .node 19801342 89 38310 38310 witSub18 witSub19
/-- Auxiliary def `witNode21`. -/
def witNode21 : WTree := .node 19391805 215 2045 2045 witNode17 witNode20
/-- Auxiliary def `witSub22`. -/
def witSub22 : WTree :=
  .node 20194425 156 1865 1865
  (.node 20177976 14 20490 20490
    (.node 20168043 43 17670 11220
      (.node 20166531 41 38310 38310
        (.node 20166363 42 17670 11220 .leaf .leaf)
        (.node 20167965 162 2945 1895 .leaf .leaf))
      (.node 20176785 167 1865 1865
        (.node 20175105 168 8345 1870 .leaf .leaf)
        (.node 20176863 44 11190 11190 .leaf .leaf)))
    (.node 20192325 160 8345 1870
      (.node 20189296 119 38270 38245
        (.node 20178087 166 8345 1870 .leaf .leaf)
        (.node 20191947 161 1865 1865 .leaf .leaf))
      (.node 20192745 157 8345 1870
        (.node 20192656 155 38310 38310 .leaf .leaf)
        (.leaf))))
  (.node 20210826 150 16985 1935
    (.node 20207985 26 29670 29670
      (.node 20195616 13 20490 20490
        (.node 20194503 42 11190 11190 .leaf .leaf)
        (.node 20195727 154 8345 1870 .leaf .leaf))
      (.node 20210196 148 29605 29630
        (.node 20208405 4 29670 29670 .leaf .leaf)
        (.leaf)))
    (.node 20847855 3 35610 23010
      (.node 20212584 40 17670 11220
        (.node 20212506 149 16985 1935 .leaf .leaf)
        (.node 20839035 1 34890 30390 .leaf .leaf))
      (.node 21015015 10 29010 14160
        (.node 20984124 4 26970 20670 .leaf .leaf)
        (.leaf))))

/-- Auxiliary def `witSub23`. -/
def witSub23 : WTree :=
  .node 21301854 4 12300 17850
  (.node 21158088 13 11190 11190
    (.node 21107814 11 12630 12630
      (.node 21041895 1 36150 30750
        (.node 21041475 8 35490 15240 .leaf .leaf)
        (.node 21046074 9 17850 12300 .leaf .leaf))
      (.node 21131628 14 17670 11220
        (.node 21130116 12 29010 14160 .leaf .leaf)
        (.leaf)))
    (.node 21226695 1 18090 26340
      (.node 21209055 3 26340 18090
        (.node 21159201 4 20490 20490 .leaf .leaf)
        (.node 21218295 1 27150 27150 .leaf .leaf))
      (.node 21231294 2 18090 26340
        (.node 21227115 0 44790 44790 .leaf .leaf)
        (.leaf))))
  (.node 22602447 16 17850 12300
    (.node 21316407 6 26340 18090
      (.node 21314727 5 25260 18060
        (.node 21305907 7 26340 18090 .leaf .leaf)
        (.node 21314895 4 26340 18090 .leaf .leaf))
      (.node 21343980 2 27150 27150
        (.node 21342867 5 26340 18090 .leaf .leaf)
        (.leaf)))
    (.node 22882650 16 35490 15240
      (.node 22796487 13 17850 12300
        (.node 22732542 22 17850 12300 .leaf .leaf)
        (.node 22867215 11 29010 14160 .leaf .leaf))
      (.node 23067870 15 35490 15240
        (.node 22908501 24 35490 15240 .leaf .leaf)
        (.leaf))))

/-- Auxiliary def `witNode24`. -/
def witNode24 : WTree := .node 21024255 3 29130 21930 witSub22 witSub23
/-- Auxiliary def `witSub25`. -/
def witSub25 : WTree :=
  .node 23567061 2 34890 30390
  (.node 23464161 23 35490 15240
    (.node 23380287 13 11370 12270
      (.node 23102541 22 19830 11430
        (.node 23093721 21 32970 14820 .leaf .leaf)
        (.node 23120622 19 35310 15210 .leaf .leaf))
      (.node 23450847 14 12630 12630
        (.node 23381400 4 21570 21570 .leaf .leaf)
        (.leaf)))
    (.node 23510382 18 29010 14160
      (.node 23478420 4 29130 21930
        (.node 23466282 22 35490 15240 .leaf .leaf)
        (.node 23493855 7 35610 23010 .leaf .leaf))
      (.node 23565948 5 34110 22410
        (.node 23511495 5 29130 21930 .leaf .leaf)
        (.leaf))))
  (.node 23704422 19 35490 15240
    (.node 23658201 22 12270 11370
      (.node 23651502 19 12270 11370
        (.node 23649381 18 34050 14850 .leaf .leaf)
        (.node 23654148 15 33150 15000 .leaf .leaf))
      (.node 23681721 4 35610 23010
        (.node 23679075 5 34530 22830 .leaf .leaf)
        (.leaf)))
    (.node 24029082 22 11190 11190
      (.node 23938404 11 34050 14850
        (.node 23705535 6 35610 23010 .leaf .leaf)
        (.node 23947644 4 34530 22830 .leaf .leaf))
      (.node 24038070 14 29010 14160
        (.node 24031203 21 35490 15240 .leaf .leaf)
        (.leaf))))

/-- Auxiliary def `witSub26`. -/
def witSub26 : WTree :=
  .node 46970858 396 44790 44790
  (.node 24075975 5 35610 23010
    (.node 24066042 19 29010 14160
      (.node 24046890 13 35490 15240
        (.node 24046722 18 35310 15210 .leaf .leaf)
        (.node 24048402 19 17670 11220 .leaf .leaf))
      (.node 24074862 18 35490 15240
        (.node 24067155 6 29130 21930 .leaf .leaf)
        (.leaf)))
    (.node 46040784 227 4390 8765
      (.node 24088764 2 36150 30750
        (.node 24088344 9 35490 15240 .leaf .leaf)
        (.node 24092943 17 35490 15240 .leaf .leaf))
      (.node 46067685 242 4390 8765
        (.node 46049604 248 4390 8765 .leaf .leaf)
        (.leaf))))
  (.node 47647278 76 42180 40980
    (.node 47507922 52 34110 22410
      (.node 47307267 49 40980 42180
        (.node 47298447 41 35400 22950 .leaf .leaf)
        (.node 47453238 83 22380 33030 .leaf .leaf))
      (.node 47638458 71 34110 22410
        (.node 47622582 43 35400 22950 .leaf .leaf)
        (.leaf)))
    (.node 47841318 84 44790 44790
      (.node 47823678 76 22410 34110
        (.node 47693583 56 22410 34110 .leaf .leaf)
        (.node 47825883 52 25860 27060 .leaf .leaf))
      (.node 48032340 368 42270 42270
        (.node 47892984 248 5685 13085 .leaf .leaf)
        (.leaf))))

/-- Auxiliary def `witNode27`. -/
def witNode27 : WTree := .node 24039582 20 29010 14160 witSub25 witSub26
/-- Auxiliary def `witNode28`. -/
def witNode28 : WTree := .node 23070516 11 35490 15240 witNode24 witNode27
/-- Auxiliary def `witNode29`. -/
def witNode29 : WTree := .node 20164773 152 2945 1895 witNode21 witNode28
/-- Auxiliary def `witNode30`. -/
def witNode30 : WTree := .node 17328786 86 9020 26170 witNode14 witNode29
/-- Auxiliary def `witSub31`. -/
def witSub31 : WTree :=
  .node 49448832 153 3525 11825
  (.node 48720998 390 43710 43710
    (.node 48420420 370 23010 35610
      (.node 48402780 364 42450 43350
        (.node 48217560 337 5685 13085 .leaf .leaf)
        (.node 48411600 348 5685 13085 .leaf .leaf))
      (.node 48588000 364 42270 42270
        (.node 48475545 242 5685 13085 .leaf .leaf)
        (.node 48712178 392 43710 43710 .leaf .leaf)))
    (.node 48958440 337 4390 8765
      (.node 48782040 370 22830 34530
        (.node 48773220 368 42450 43350 .leaf .leaf)
        (.node 48808941 327 44750 44725 .leaf .leaf))
      (.node 48994161 326 44750 44725
        (.node 48976080 348 4390 8765 .leaf .leaf)
        (.leaf))))
  (.node 51196887 41 43140 42390
    (.node 51028058 395 24830 17955
      (.node 50004492 198 2950 8375
        (.node 49588188 259 25720 24470 .leaf .leaf)
        (.node 50133264 216 3310 8585 .leaf .leaf))
      (.node 51188067 49 33240 22740
        (.node 51046517 394 44790 44790 .leaf .leaf)
        (.leaf)))
    (.node 51704037 76 43260 41160
      (.node 51591141 43 34110 22410
        (.node 51342858 83 30120 33570 .leaf .leaf)
        (.node 51688161 52 35400 22950 .leaf .leaf))
      (.node 51776802 52 18090 26340
        (.node 51730497 71 35400 22950 .leaf .leaf)
        (.leaf))))

/-- Auxiliary def `witSub32`. -/
def witSub32 : WTree :=
  .node 53532492 198 2985 10535
  (.node 52416137 388 43710 43710
    (.node 52170684 160 3525 11825
      (.node 51924537 76 30180 34830
        (.node 51891462 56 30180 34830 .leaf .leaf)
        (.node 52028057 389 30750 36150 .leaf .leaf))
      (.node 52407317 390 30385 34885
        (.node 52283139 366 42270 42270 .leaf .leaf)
        (.leaf)))
    (.node 52778198 391 30750 36150
      (.node 52477179 373 42270 42270
        (.node 52468359 369 42450 43350 .leaf .leaf)
        (.node 52504080 322 43670 43645 .leaf .leaf))
      (.node 53059740 323 44750 44725
        (.node 52922148 239 32595 22095 .leaf .leaf)
        (.leaf))))
  (.node 55401822 52 25680 20580
    (.node 54556058 395 32600 22275
      (.node 54088152 153 3310 8585
        (.node 53663028 239 24820 16695 .leaf .leaf)
        (.node 54208104 160 3310 8585 .leaf .leaf))
      (.node 55287162 56 21150 21150
        (.node 54750917 395 38310 38310 .leaf .leaf)
        (.leaf)))
    (.node 55577781 56 28920 21870
      (.node 55426518 84 38310 38310
        (.node 55417698 76 21150 21150 .leaf .leaf)
        (.node 55480761 52 17910 19860 .leaf .leaf))
      (.node 55620117 76 28920 21870
        (.node 55593657 84 38130 38130 .leaf .leaf)
        (.leaf))))

/-- Auxiliary def `witNode33`. -/
def witNode33 : WTree := .node 51889257 84 44610 44610 witSub31 witSub32
/-- Auxiliary def `witSub34`. -/
def witSub34 : WTree :=
  .node 56578920 323 43670 43645
  (.node 55999377 73 30180 34830
    (.node 55964097 79 15210 35310
      (.node 55787697 79 43260 41160
        (.node 55763001 55 28920 21870 .leaf .leaf)
        (.node 55805337 75 28920 21870 .leaf .leaf))
      (.node 55981737 80 26340 18090
        (.node 55972917 80 19860 17910 .leaf .leaf)
        (.node 55990557 73 28920 21870 .leaf .leaf)))
    (.node 56172759 369 42270 42270
      (.node 56060304 216 3525 11825
        (.node 56008197 79 15240 35490 .leaf .leaf)
        (.node 56111717 391 43345 42445 .leaf .leaf))
      (.node 56560839 373 42450 43350
        (.node 56543199 366 42450 43350 .leaf .leaf)
        (.leaf))))
  (.node 59362443 52 41850 41850
    (.node 57737868 255 25720 24470
      (.node 56861858 387 33495 29870
        (.node 56811768 259 33495 29870 .leaf .leaf)
        (.node 56949360 322 44750 44725 .leaf .leaf))
      (.node 57755508 246 14380 31605
        (.node 57746688 168 43000 39800 .leaf .leaf)
        (.leaf)))
    (.node 59556042 43 41850 41850
      (.node 59494743 43 43140 42390
        (.node 59492538 71 41850 41850 .leaf .leaf)
        (.node 59510178 76 34410 15060 .leaf .leaf))
      (.node 59670702 52 43140 42390
        (.node 59668497 76 35490 15240 .leaf .leaf)
        (.leaf))))

/-- Auxiliary def `witSub35`. -/
def witSub35 : WTree :=
  .node 60432819 365 42450 43350
  (.node 59944122 55 22410 34110
    (.node 59880177 67 35400 22950
      (.node 59862537 72 42180 40980
        (.node 59853717 75 43260 41160 .leaf .leaf)
        (.node 59871357 72 43260 41160 .leaf .leaf))
      (.node 59897817 75 42180 40980
        (.node 59888997 67 43140 42390 .leaf .leaf)
        (.leaf)))
    (.node 60247599 367 42450 43350
      (.node 60056577 79 35490 15240
        (.node 60041142 55 30180 34830 .leaf .leaf)
        (.node 60074217 75 30180 34830 .leaf .leaf))
      (.node 60283320 318 43670 43645
        (.node 60256419 341 3575 4475 .leaf .leaf)
        (.leaf))))
  (.node 60838980 321 44750 44725
    (.node 60635679 341 3395 3395
      (.node 60468540 310 3525 11825
        (.node 60450459 346 3575 4475 .leaf .leaf)
        (.node 60626859 346 3395 3395 .leaf .leaf))
      (.node 60701388 255 33495 29870
        (.node 60653760 321 43670 43645 .leaf .leaf)
        (.leaf)))
    (.node 61209420 310 3310 8585
      (.node 61024200 318 44750 44725
        (.node 60895428 246 14415 33765 .leaf .leaf)
        (.node 61089468 168 44295 44120 .leaf .leaf))
      (.node 62092380 4 22830 34530
        (.node 62091267 13 11580 25230 .leaf .leaf)
        (.leaf))))

/-- Auxiliary def `witNode36`. -/
def witNode36 : WTree := .node 59703777 71 43140 42390 witSub34 witSub35
/-- Auxiliary def `witNode37`. -/
def witNode37 : WTree := .node 55674801 55 21150 21150 witNode33 witNode36
/-- Auxiliary def `witSub38`. -/
def witSub38 : WTree :=
  .node 62321134 203 30390 34890
  (.node 62273931 125 1935 16985
    (.node 62205276 7 43350 42450
      (.node 62177703 22 43260 41160
        (.node 62175582 23 43260 41160 .leaf .leaf)
        (.node 62180580 4 30390 34890 .leaf .leaf))
      (.node 62222916 5 30390 34890
        (.node 62221803 18 30300 33600 .leaf .leaf)
        (.node 62271280 115 44750 44725 .leaf .leaf)))
    (.node 62276487 34 11610 26310
      (.node 62274729 121 8415 16990
        (.node 62274309 124 8415 16990 .leaf .leaf)
        (.node 62276409 120 1935 16985 .leaf .leaf))
      (.node 62277711 118 8415 16990
        (.node 62277600 11 23010 35610 .leaf .leaf)
        (.leaf))))
  (.node 62360361 54 12300 17850
    (.node 62347047 35 12900 26850
      (.node 62340144 238 8530 8530
        (.node 62321554 222 44790 44790 .leaf .leaf)
        (.node 62346969 123 2150 17525 .leaf .leaf))
      (.node 62358603 224 1870 8345
        (.node 62357784 241 1870 8345 .leaf .leaf)
        (.leaf)))
    (.node 62374731 118 8630 17530
      (.node 62362482 52 12300 17850
        (.node 62362404 215 2050 8525 .leaf .leaf)
        (.node 62374620 11 30750 36150 .leaf .leaf))
      (.node 62385126 219 1870 8345
        (.node 62382475 128 43670 43645 .leaf .leaf)
        (.leaf))))

/-- Auxiliary def `witSub39`. -/
def witSub39 : WTree :=
  .node 63981477 74 42180 40980
  (.node 62406582 50 11220 17670
    (.node 62390166 214 8530 8530
      (.node 62390035 93 27150 27150
        (.node 62386323 216 8350 8350 .leaf .leaf)
        (.node 62390055 16 27150 27150 .leaf .leaf))
      (.node 62406504 207 1870 8345
        (.node 62404824 208 8350 8350 .leaf .leaf)
        (.leaf)))
    (.node 63840363 195 13065 13065
      (.node 62407806 206 8530 8530
        (.node 62407695 15 27150 27150 .leaf .leaf)
        (.node 63295817 395 30720 36120 .leaf .leaf))
      (.node 63979719 350 38310 38310
        (.node 63842121 46 33030 22380 .leaf .leaf)
        (.leaf))))
  (.node 64217980 89 36150 30750
    (.node 64173617 383 43680 43680
      (.node 64027782 54 22410 34110
        (.node 64026024 223 3015 17015 .leaf .leaf)
        (.node 64076597 386 2120 11045 .leaf .leaf))
      (.node 64175517 83 43680 43680
        (.node 64173759 349 44790 44790 .leaf .leaf)
        (.leaf)))
    (.node 64226820 12 43710 43710
      (.node 64218111 138 8780 12130
        (.node 64218000 12 36150 30750 .leaf .leaf)
        (.node 64226800 89 43710 43710 .leaf .leaf))
      (.node 64266910 265 20670 26970
        (.node 64226931 138 8990 25090 .leaf .leaf)
        (.leaf))))

/-- Auxiliary def `witNode40`. -/
def witNode40 : WTree := .node 62386234 175 42450 43350 witSub38 witSub39
/-- Auxiliary def `witSub41`. -/
def witSub41 : WTree :=
  .node 64566942 271 43350 42450
  (.node 64507659 358 23010 35610
    (.node 64422546 187 31425 14350
      (.node 64372791 23 30750 36150
        (.node 64372771 100 30750 36150 .leaf .leaf)
        (.node 64372902 272 30750 36150 .leaf .leaf))
      (.node 64427586 154 8745 11770
        (.node 64427475 13 34890 30390 .leaf .leaf)
        (.leaf)))
    (.node 64558122 267 34890 30390
      (.node 64542246 166 8780 12130
        (.node 64542135 14 36150 30750 .leaf .leaf)
        (.node 64558011 18 34890 30390 .leaf .leaf))
      (.node 64566831 22 43350 42450
        (.node 64563099 325 21930 29130 .leaf .leaf)
        (.leaf))))
  (.node 64692879 354 42450 43350
    (.node 64613136 16 42450 43350
      (.node 64609404 218 8415 16990
        (.node 64609315 147 42450 43350 .leaf .leaf)
        (.node 64613116 93 42450 43350 .leaf .leaf))
      (.node 64654990 264 27150 27150
        (.node 64613247 214 8955 24730 .leaf .leaf)
        (.leaf)))
    (.node 64745436 13 30750 36150
      (.node 64743231 22 23010 35610
        (.node 64701699 361 23010 35610 .leaf .leaf)
        (.node 64743342 271 23010 35610 .leaf .leaf))
      (.node 64753291 136 43670 43645
        (.node 64745547 154 8630 17530 .leaf .leaf)
        (.leaf))))

/-- Auxiliary def `witSub42`. -/
def witSub42 : WTree :=
  .node 64900878 78 29670 29670
  (.node 64814364 180 2265 11765
    (.node 64760871 24 43710 43710
      (.node 64757139 324 21930 29130
        (.node 64757050 193 21930 29130 .leaf .leaf)
        (.node 64760851 101 43710 43710 .leaf .leaf))
      (.node 64812684 181 8745 11770
        (.node 64760982 273 43710 43710 .leaf .leaf)
        (.leaf)))
    (.node 64884924 185 5540 13415
      (.node 64815555 14 34890 30390
        (.node 64814442 47 13590 21090 .leaf .leaf)
        (.node 64815666 166 8745 11770 .leaf .leaf))
      (.node 64900800 304 29670 29670
        (.node 64885002 47 33240 22740 .leaf .leaf)
        (.leaf))))
  (.node 64954911 18 36150 30750
    (.node 64928562 271 42270 42270
      (.node 64912686 154 8780 12130
        (.node 64912575 13 36150 30750 .leaf .leaf)
        (.node 64928451 22 42270 42270 .leaf .leaf))
      (.node 64953798 61 36150 30750
        (.node 64953720 277 36150 30750 .leaf .leaf)
        (.leaf)))
    (.node 65000025 156 1935 16985
      (.node 64998256 155 36150 30750
        (.node 64955022 267 36150 30750 .leaf .leaf)
        (.node 64998345 157 8415 16990 .leaf .leaf))
      (.node 65001216 13 23010 35610
        (.node 65000103 42 11610 26310 .leaf .leaf)
        (.leaf))))

/-- Auxiliary def `witNode43`. -/
def witNode43 : WTree := .node 64755942 371 23010 35610 witSub41 witSub42
/-- Auxiliary def `witNode44`. -/
def witNode44 : WTree := .node 64275730 265 27150 27150 witNode40 witNode43
/-- Auxiliary def `witNode45`. -/
def witNode45 : WTree := .node 62153007 14 12840 25590 witNode37 witNode44
/-- Auxiliary def `witSub46`. -/
def witSub46 : WTree :=
  .node 65146080 312 30750 36150
  (.node 65113651 101 29670 29670
    (.node 65086020 303 29670 29670
      (.node 65044750 251 30750 36150
        (.node 65025871 264 20670 26970 .leaf .leaf)
        (.node 65053570 221 43710 43710 .leaf .leaf))
      (.node 65088225 217 2150 17525
        (.node 65086098 77 29670 29670 .leaf .leaf)
        (.node 65088303 53 12900 26850 .leaf .leaf)))
    (.node 65115876 16 43710 43710
      (.node 65113782 273 29670 29670
        (.node 65113671 24 29670 29670 .leaf .leaf)
        (.node 65115856 93 43710 43710 .leaf .leaf))
      (.node 65145991 163 30750 36150
        (.node 65115987 214 8990 25090 .leaf .leaf)
        (.leaf))))
  (.node 65271318 69 38070 37920
    (.node 65149062 271 30750 36150
      (.node 65147838 66 30750 36150
        (.node 65147760 283 30750 36150 .leaf .leaf)
        (.node 65148951 22 30750 36150 .leaf .leaf))
      (.node 65271240 302 29670 29670
        (.node 65257800 357 8530 8530 .leaf .leaf)
        (.leaf)))
    (.node 65280138 73 38310 38310
      (.node 65278017 74 11220 17670
        (.node 65276259 335 38310 38310 .leaf .leaf)
        (.node 65280060 295 38310 38310 .leaf .leaf))
      (.node 65285079 339 44790 44790
        (.node 65284260 325 44750 44725 .leaf .leaf)
        (.leaf))))

/-- Auxiliary def `witSub47`. -/
def witSub47 : WTree :=
  .node 65324238 62 36150 30750
  (.node 65307822 271 20670 26970
    (.node 65299002 270 38130 38130
      (.node 65288958 71 12300 17850
        (.node 65288880 300 44790 44790 .leaf .leaf)
        (.node 65298891 21 38130 38130 .leaf .leaf))
      (.node 65307711 22 20670 26970
        (.node 65303979 323 44610 44610 .leaf .leaf)
        (.leaf)))
    (.node 65316642 271 27150 27150
      (.node 65312799 319 38130 38130
        (.node 65311602 353 1870 8345 .leaf .leaf)
        (.node 65316531 22 27150 27150 .leaf .leaf))
      (.node 65324160 278 36150 30750
        (.node 65322480 309 36150 30750 .leaf .leaf)
        (.leaf))))
  (.node 65339322 328 38310 38310
    (.node 65333058 63 30750 36150
      (.node 65325462 268 36150 30750
        (.node 65325351 19 36150 30750 .leaf .leaf)
        (.node 65332980 279 30750 36150 .leaf .leaf))
      (.node 65334282 268 34890 30390
        (.node 65334171 19 34890 30390 .leaf .leaf)
        (.leaf)))
    (.node 65341878 65 38310 38310
      (.node 65340120 311 38310 38310
        (.node 65339700 314 38270 38245 .leaf .leaf)
        (.node 65341800 281 38310 38310 .leaf .leaf))
      (.node 65343102 270 38310 38310
        (.node 65342991 21 38310 38310 .leaf .leaf)
        (.leaf))))

/-- Auxiliary def `witNode48`. -/
def witNode48 : WTree := .node 65286837 74 12300 17850 witSub46 witSub47
/-- Auxiliary def `witSub49`. -/
def witSub49 : WTree :=
  .node 66095337 16 42270 42270
  (.node 66051888 39 12720 20370
    (.node 65982552 118 8410 15910
      (.node 65981328 34 11580 25230
        (.node 65981250 120 1930 15905 .leaf .leaf)
        (.node 65982441 11 22830 34530 .leaf .leaf))
      (.node 66026416 202 43350 42450
        (.node 65998717 205 20670 26970 .leaf .leaf)
        (.node 66051810 143 2120 11045 .leaf .leaf)))
    (.node 66079461 12 29670 29670
      (.node 66067764 57 18060 25260
        (.node 66067686 247 3010 15935 .leaf .leaf)
        (.node 66079441 89 29670 29670 .leaf .leaf))
      (.node 66095317 93 42270 42270
        (.node 66079572 138 8600 11050 .leaf .leaf)
        (.leaf))))
  (.node 66121908 154 8410 15910
    (.node 66120606 156 1930 15905
      (.node 66118837 155 29670 29670
        (.node 66095448 214 8950 23650 .leaf .leaf)
        (.node 66118926 157 8410 15910 .leaf .leaf))
      (.node 66121797 13 22830 34530
        (.node 66120684 42 11580 25230 .leaf .leaf)
        (.leaf)))
    (.node 66423930 158 24730 8955
      (.node 66352881 4 23010 35610
        (.node 66351768 13 11610 26310 .leaf .leaf)
        (.node 66423804 194 8530 8530 .leaf .leaf))
      (.node 66437244 159 2050 8525
        (.node 66435201 42 25260 18060 .leaf .leaf)
        (.leaf))))

/-- Auxiliary def `witSub50`. -/
def witSub50 : WTree :=
  .node 66468912 177 23650 8950
  (.node 66461163 160 24730 8955
    (.node 66442263 189 8530 8530
      (.node 66439968 38 12300 17850
        (.node 66439890 140 2050 8525 .leaf .leaf)
        (.node 66441570 144 3835 26285 .leaf .leaf))
      (.node 66459966 187 23650 8950
        (.node 66444021 48 12300 17850 .leaf .leaf)
        (.leaf)))
    (.node 66467521 89 44790 44790
      (.node 66465006 154 8530 8530
        (.node 66464895 13 27150 27150 .leaf .leaf)
        (.node 66466261 110 44750 44725 .leaf .leaf))
      (.node 66467652 138 9020 26170
        (.node 66467541 12 44790 44790 .leaf .leaf)
        (.leaf))))
  (.node 66490242 47 12300 17850
    (.node 66488064 170 24730 8955
      (.node 66469983 179 8530 8530
        (.node 66469894 174 42450 43350 .leaf .leaf)
        (.node 66487686 192 23650 8950 .leaf .leaf))
      (.node 66490164 180 2050 8525
        (.node 66488484 181 8530 8530 .leaf .leaf)
        (.leaf)))
    (.node 67000217 394 43680 43680
      (.node 66491466 166 8530 8530
        (.node 66491355 14 27150 27150 .leaf .leaf)
        (.node 66613460 395 33895 22395 .leaf .leaf))
      (.node 67674606 232 3835 26285
        (.node 67535250 133 3655 19805 .leaf .leaf)
        (.leaf))))

/-- Auxiliary def `witNode51`. -/
def witNode51 : WTree := .node 66437322 43 12300 17850 witSub49 witSub50
/-- Auxiliary def `witNode52`. -/
def witNode52 : WTree := .node 65979570 121 8410 15910 witNode48 witNode51
/-- Auxiliary def `witSub53`. -/
def witSub53 : WTree :=
  .node 68239779 334 3735 24785
  (.node 67925781 57 13590 21090
    (.node 67869339 351 38310 38310
      (.node 67780997 377 2105 3305
        (.node 67731741 56 11430 19830 .leaf .leaf)
        (.node 67869197 381 36120 30720 .leaf .leaf))
      (.node 67923330 131 3655 19805
        (.node 67871097 82 36120 30720 .leaf .leaf)
        (.node 67924023 246 8745 11770 .leaf .leaf)))
    (.node 68169077 386 38125 38125
      (.node 68054559 346 38310 38310
        (.node 68035785 261 32275 30100 .leaf .leaf)
        (.node 68056317 78 13590 21090 .leaf .leaf))
      (.node 68229825 263 5815 21065
        (.node 68221005 250 7075 34025 .leaf .leaf)
        (.leaf))))
  (.node 68259177 80 44790 44790
    (.node 68256726 218 3835 26285
      (.node 68248599 347 44790 44790
        (.node 68241537 74 22410 34110 .leaf .leaf)
        (.node 68250357 77 11430 19830 .leaf .leaf))
      (.node 68257419 332 44790 44790
        (.node 68257277 379 44790 44790 .leaf .leaf)
        (.leaf)))
    (.node 68313363 218 8385 10510
      (.node 68312166 219 1905 10505
        (.node 68309515 128 44750 44725 .leaf .leaf)
        (.node 68313274 147 34890 30390 .leaf .leaf))
      (.node 68317095 16 34890 30390
        (.node 68317075 93 34890 30390 .leaf .leaf)
        (.leaf))))

/-- Auxiliary def `witSub54`. -/
def witSub54 : WTree :=
  .node 68505072 118 8840 19690
  (.node 68452630 193 23010 35610
    (.node 68431866 154 8600 11050
      (.node 68397279 356 23010 35610
        (.node 68359390 264 26970 20670 .leaf .leaf)
        (.node 68431755 13 29670 29670 .leaf .leaf))
      (.node 68447742 271 21930 29130
        (.node 68447631 22 21930 29130 .leaf .leaf)
        (.leaf)))
    (.node 68456562 273 36150 30750
      (.node 68456431 101 36150 30750
        (.node 68452719 324 23010 35610 .leaf .leaf)
        (.node 68456451 24 36150 30750 .leaf .leaf))
      (.node 68504961 11 38310 38310
        (.node 68487321 4 38130 38130 .leaf .leaf)
        (.leaf))))
  (.node 68688417 7 44610 44610
    (.node 68637939 314 34890 30390
      (.node 68507403 230 8745 11770
        (.node 68506332 135 5815 21065 .leaf .leaf)
        (.node 68591445 192 5815 21065 .leaf .leaf))
      (.node 68641782 270 34890 30390
        (.node 68641671 21 34890 30390 .leaf .leaf)
        (.leaf)))
    (.node 68823159 315 42450 43350
      (.node 68785359 362 23010 35610
        (.node 68776665 191 3835 26285 .leaf .leaf)
        (.node 68785485 191 3655 19805 .leaf .leaf))
      (.node 68827002 271 42450 43350
        (.node 68826891 22 42450 43350 .leaf .leaf)
        (.leaf))))

/-- Auxiliary def `witNode55`. -/
def witNode55 : WTree := .node 68317206 214 8745 11770 witSub53 witSub54
/-- Auxiliary def `witSub56`. -/
def witSub56 : WTree :=
  .node 68898024 207 1905 10505
  (.node 68838468 214 9020 26170
    (.node 68837077 114 44750 44725
      (.node 68835711 22 34890 30390
        (.node 68831979 315 34890 30390 .leaf .leaf)
        (.node 68835822 271 34890 30390 .leaf .leaf))
      (.node 68838357 16 44790 44790
        (.node 68838337 93 44790 44790 .leaf .leaf)
        (.leaf)))
    (.node 68895546 211 1905 10505
      (.node 68840710 196 23010 35610
        (.node 68839728 260 3835 26285 .leaf .leaf)
        (.node 68840799 327 23010 35610 .leaf .leaf))
      (.node 68896344 208 8385 10510
        (.node 68895924 210 8385 10510 .leaf .leaf)
        (.leaf))))
  (.node 68982417 74 18060 25260
    (.node 68959764 169 2120 11045
      (.node 68899215 15 34890 30390
        (.node 68898102 50 11430 19830 .leaf .leaf)
        (.node 68899326 206 8745 11770 .leaf .leaf))
      (.node 68980659 333 38310 38310
        (.node 68959842 45 12720 20370 .leaf .leaf)
        (.leaf)))
    (.node 68987526 166 8600 11050
      (.node 68984538 71 38310 38310
        (.node 68984460 293 38310 38310 .leaf .leaf)
        (.node 68987415 14 29670 29670 .leaf .leaf))
      (.node 69012111 22 22830 34530
        (.node 69008379 318 38130 38130 .leaf .leaf)
        (.leaf))))

/-- Auxiliary def `witSub57`. -/
def witSub57 : WTree :=
  .node 69165737 380 38310 38310
  (.node 69128830 226 38310 38310
    (.node 69029751 19 29670 29670
      (.node 69028560 278 29670 29670
        (.node 69026880 309 29670 29670 .leaf .leaf)
        (.node 69028638 62 29670 29670 .leaf .leaf))
      (.node 69109531 262 20670 26970
        (.node 69029862 268 29670 29670 .leaf .leaf)
        (.leaf)))
    (.node 69147420 355 42450 43350
      (.node 69137650 228 44790 44790
        (.node 69137230 249 43710 43710 .leaf .leaf)
        (.node 69139277 385 44790 44790 .leaf .leaf))
      (.node 69160938 70 44550 44400
        (.node 69160860 301 29670 29670 .leaf .leaf)
        (.leaf))))
  (.node 69174699 338 44790 44790
    (.node 69169758 74 38310 38310
      (.node 69167637 81 38310 38310
        (.node 69165879 336 38310 38310 .leaf .leaf)
        (.node 69169680 297 38310 38310 .leaf .leaf))
      (.node 69174557 381 44790 44790
        (.node 69173880 324 44750 44725 .leaf .leaf)
        (.leaf)))
    (.node 69188511 22 44610 44610
      (.node 69178500 299 44790 44790
        (.node 69176457 82 44790 44790 .leaf .leaf)
        (.node 69178578 76 44790 44790 .leaf .leaf))
      (.node 69193510 186 44610 44610
        (.node 69188622 271 44610 44610 .leaf .leaf)
        (.leaf))))

end Marcus62

end

end Papers.marcus_m6k2_all_rank
