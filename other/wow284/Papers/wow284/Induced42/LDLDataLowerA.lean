module

/-
Copyright (c) 2026 Samuil Petkov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuil Petkov
-/

/- Source paper attribution (adapted work):
Samuil Petkov, "Counterexamples, Spectral Obstructions, and Deletion Stability
for WOW-284", Hexagon 2611.00564v1 (2026), https://hexagonmath.org/2611.00564v1,
CC BY 4.0.
Adapted from https://github.com/SamPetkov/wow284
(commit 17413ac60ecc).
-/

public import Papers.wow284.FastEval

/-!
# Induced42 Bareiss LDL certificate (Bareiss lower factor rows 0..31)
-/

namespace Papers.wow284

@[expose] public section

namespace Wow284.Induced42

open Wow284.FastEval

/-- Balanced binary tree for row `0` of `bpad`. -/
def bpadRow0 : BTree ℤ :=
  .leaf 6

/-- Balanced binary tree for row `1` of `bpad`. -/
def bpadRow1 : BTree ℤ :=
  .b2 0 1 35

/-- Balanced binary tree for row `2` of `bpad`. -/
def bpadRow2 : BTree ℤ :=
  .node 1 (.leaf 2) (.b2 1 10 170)

/-- Balanced binary tree for row `3` of `bpad`. -/
def bpadRow3 : BTree ℤ :=
  .b4 0 2 10 (-5) 825

/-- Balanced binary tree for row `4` of `bpad`. -/
def bpadRow4 : BTree ℤ :=
  .node 2 (.b2 0 2 10) (.node 3 (.leaf 30) (.b2 3 (-20) 3880))

/-- Balanced binary tree for row `5` of `bpad`. -/
def bpadRow5 : BTree ℤ :=
  .node 3 (.node 1 (.leaf 2) (.b2 1 10 30)) (.node 4 (.leaf 150) (.b2 4 (-225) 17575))

/-- Balanced binary tree for row `6` of `bpad`. -/
def bpadRow6 : BTree ℤ :=
  .node 3 (.node 1 (.leaf 2) (.b2 1 10 (-5))) (.b4 3 145 745 (-855) 79420)

/-- Balanced binary tree for row `7` of `bpad`. -/
def bpadRow7 : BTree ℤ :=
  .b8 0 2 10 65 155 455 1535 11685 300105

/-- Balanced binary tree for row `8` of `bpad`. -/
def bpadRow8 : BTree ℤ :=
  .node 4
  (.b4 0 2 10 30 150)
  (.node 6 (.b2 4 600 6160) (.node 7 (.leaf 11685) (.b2 7 (-76095) 1061100)))

/-- Balanced binary tree for row `9` of `bpad`. -/
def bpadRow9 : BTree ℤ :=
  .node 5
  (.node 2 (.b2 0 2 10) (.node 3 (.leaf 30) (.b2 3 320 620)))
  (.node 7 (.b2 5 1580 7505) (.node 8 (.leaf (-855)) (.b2 8 (-288360) 3732480)))

/-- Balanced binary tree for row `10` of `bpad`. -/
def bpadRow10 : BTree ℤ :=
  .node 5
  (.node 2 (.b2 0 2 10) (.node 3 (.leaf 30) (.b2 3 150 600)))
  (.node 8
    (.node 6 (.leaf 2280) (.b2 6 28405 (-855)))
    (.node 9 (.leaf (-4050)) (.b2 9 (-1020600) 13122000)))

/-- Balanced binary tree for row `11` of `bpad`. -/
def bpadRow11 : BTree ℤ :=
  .node 6
  (.node 3 (.node 1 (.leaf 2) (.b2 1 10 30)) (.node 4 (.leaf 150) (.b2 4 1425 2505)))
  (.node 9
    (.node 7 (.leaf 7505) (.b2 7 (-76095) (-76140)))
    (.node 10 (.leaf (-87480)) (.b2 10 (-3674160) 42515280)))

/-- Balanced binary tree for row `12` of `bpad`. -/
def bpadRow12 : BTree ℤ :=
  .node 6
  (.node 3 (.node 1 (.leaf 2) (.b2 1 10 65)) (.node 4 (.leaf 155) (.b2 4 455 1535)))
  (.node 9 (.node 7 (.leaf 11685) (.b2 7 61845 71820)) (.b4 9 59940 29160 3411720 152215200))

/-- Balanced binary tree for row `13` of `bpad`. -/
def bpadRow13 : BTree ℤ :=
  .node 7
  (.node 3 (.node 1 (.leaf 2) (.b2 1 10 30)) (.b4 3 150 1425 2505 7505))
  (.node 10
    (.node 8 (.leaf 3325) (.b2 8 (-45) (-11340)))
    (.b4 10 145800 10497600 (-43827480) 499787820))

/-- Balanced binary tree for row `14` of `bpad`. -/
def bpadRow14 : BTree ℤ :=
  .node 7
  (.node 3 (.node 1 (.leaf 2) (.b2 1 10 30)) (.b4 3 150 600 2280 28405))
  (.b8 7 (-855) (-4050) 40500 2945160 3411720 (-1312200) (-158265900) 1624673700)

/-- Balanced binary tree for row `15` of `bpad`. -/
def bpadRow15 : BTree ℤ :=
  .node 8
  (.b8 0 2 10 30 320 620 1580 7505 (-855))
  (.b8 8 11745 837540 962280 1049760 (-1312200) (-6050700) (-521637570) 5271076305)

/-- Balanced binary tree for row `16` of `bpad`. -/
def bpadRow16 : BTree ℤ :=
  .node 8
  (.b8 0 2 10 30 150 600 6160 11685 3325)
  (.node 12
    (.b4 8 236880 272160 233280 1049760)
    (.node 14
      (.b2 12 (-43827480) (-49878180))
      (.node 15 (.leaf (-71727930)) (.b2 15 (-1770565005) 15171874190))))

/-- Balanced binary tree for row `17` of `bpad`. -/
def bpadRow17 : BTree ℤ :=
  .node 9
  (.node 4
    (.b4 0 2 10 65 155)
    (.node 6 (.b2 4 455 1535) (.node 7 (.leaf 11685) (.b2 7 61845 71820))))
  (.node 13
    (.b4 9 59940 29160 3411720 24669360)
    (.node 15
      (.b2 13 20732760 8631360)
      (.node 16 (.leaf (-30329640)) (.b2 16 760573935 52693800555))))

/-- Balanced binary tree for row `18` of `bpad`. -/
def bpadRow18 : BTree ℤ :=
  .node 9
  (.node 4
    (.b4 0 2 10 30 150)
    (.node 6 (.b2 4 600 2280) (.node 7 (.leaf 28405) (.b2 7 (-855) (-4050)))))
  (.node 14
    (.node 11 (.b2 9 40500 2945160) (.node 12 (.leaf 3411720) (.b2 12 (-1312200) (-6050700))))
    (.node 16
      (.b2 14 283576140 244615140)
      (.node 17 (.leaf 168179715) (.b2 17 (-15596088695) 166979939500))))

/-- Balanced binary tree for row `19` of `bpad`. -/
def bpadRow19 : BTree ℤ :=
  .node 10
  (.node 5
    (.node 2 (.b2 0 2 10) (.node 3 (.leaf 30) (.b2 3 150 600)))
    (.node 7 (.b2 5 6160 11685) (.node 8 (.leaf 3325) (.b2 8 236880 272160))))
  (.node 15
    (.node 12
      (.b2 10 233280 1049760)
      (.node 13 (.leaf (-1312200)) (.b2 13 (-6050700) (-21849750))))
    (.node 17
      (.b2 15 (-74163375) 2899775285)
      (.node 18 (.leaf (-786233195)) (.b2 18 (-54975366875) 522457203125))))

/-- Balanced binary tree for row `20` of `bpad`. -/
def bpadRow20 : BTree ℤ :=
  .node 10
  (.node 5
    (.node 2 (.b2 0 2 10) (.node 3 (.leaf 30) (.b2 3 150 1425)))
    (.node 7 (.b2 5 2505 7505) (.node 8 (.leaf 3325) (.b2 8 (-45) (-11340)))))
  (.node 15
    (.node 12
      (.b2 10 145800 10497600)
      (.node 13 (.leaf (-1312200)) (.b2 13 86969700 74868300)))
    (.node 18
      (.node 16 (.leaf 38803050) (.b2 16 168179715 (-786233195)))
      (.node 19 (.leaf (-3538902125)) (.b2 19 (-175470040625) 1629019218750))))

/-- Balanced binary tree for row `21` of `bpad`. -/
def bpadRow21 : BTree ℤ :=
  .node 11
  (.node 5
    (.node 2 (.b2 0 2 10) (.node 3 (.leaf 30) (.b2 3 320 620)))
    (.node 8
      (.node 6 (.leaf 1580) (.b2 6 7505 (-855)))
      (.node 9 (.leaf 11745) (.b2 9 837540 962280))))
  (.node 16
    (.node 13
      (.b2 11 1049760 (-1312200))
      (.node 14 (.leaf (-6050700)) (.b2 14 (-21849750) 918692775)))
    (.node 19
      (.node 17 (.leaf 760573935) (.b2 17 (-15596088695) (-18762849875)))
      (.node 20 (.leaf (-30789584375)) (.b2 20 (-581376640625) 4432333984375))))

/-- Balanced binary tree for row `22` of `bpad`. -/
def bpadRow22 : BTree ℤ :=
  .node 11
  (.node 5
    (.node 2 (.b2 0 3 9) (.node 3 (.leaf 20) (.b2 3 (-70) 380)))
    (.node 8
      (.node 6 (.leaf 2220) (.b2 6 10545 18905))
      (.node 9 (.leaf (-226350)) (.b2 9 259200 933120))))
  (.node 17
    (.node 14
      (.node 12 (.leaf 4199040) (.b2 12 8922960 (-119526840)))
      (.node 15 (.leaf (-74012130)) (.b2 15 522006345 2131823045)))
    (.node 20
      (.node 18 (.leaf 2894754995) (.b2 18 (-44579303395) (-6206135375)))
      (.node 21 (.leaf 138547268750) (.b2 21 561099687500 13183555000000))))

/-- Balanced binary tree for row `23` of `bpad`. -/
def bpadRow23 : BTree ℤ :=
  .node 12
  (.node 6
    (.node 3 (.node 1 (.leaf 1) (.b2 1 11 75)) (.node 4 (.leaf 205) (.b2 4 (-170) 2070)))
    (.node 9
      (.node 7 (.leaf 18620) (.b2 7 72960 140265))
      (.node 10 (.leaf (-730620)) (.b2 10 (-204120) 8922960))))
  (.node 18
    (.node 15
      (.node 13 (.leaf 27818640) (.b2 13 69080040 (-375780870)))
      (.node 16 (.leaf 147381705) (.b2 16 2030884790 7808224380)))
    (.node 21
      (.node 19 (.leaf 20286055350) (.b2 19 (-130677126250) (-13160640625)))
      (.node 22 (.leaf 696175390625) (.b2 22 3117451562500 28550948250000))))

/-- Balanced binary tree for row `24` of `bpad`. -/
def bpadRow24 : BTree ℤ :=
  .node 12
  (.node 6
    (.node 3 (.node 1 (.leaf 2) (.b2 1 4 75)) (.node 4 (.leaf 205) (.b2 4 655 (-1585))))
    (.node 9
      (.node 7 (.leaf 14440) (.b2 7 72960 203445))
      (.node 10 (.leaf 335340) (.b2 10 (-2711880) 4199040))))
  (.node 18
    (.node 15
      (.node 13 (.leaf 27818640) (.b2 13 52167240 217485810))
      (.node 16 (.leaf (-1221312915)) (.b2 16 1342750090 7808224380)))
    (.node 21
      (.node 19 (.leaf 23143636725) (.b2 19 62465720625 (-404586187500)))
      (.b4 21 293235937500 (-589591406250) 8626377375000 60765474000000)))

/-- Balanced binary tree for row `25` of `bpad`. -/
def bpadRow25 : BTree ℤ :=
  .node 13
  (.node 6
    (.node 3 (.node 1 (.leaf 2) (.b2 1 16 20)) (.node 4 (.leaf 100) (.b2 4 400 1520)))
    (.node 9
      (.node 7 (.leaf (-10355)) (.b2 7 18905 89550))
      (.b4 9 283500 1953720 (-7610760) 8922960)))
  (.node 19
    (.node 16
      (.node 14 (.leaf 58057560) (.b2 14 249461370 431270595))
      (.node 17 (.leaf (-3352311325)) (.b2 17 2894754995 18287486855)))
    (.node 22
      (.node 20 (.leaf 68438008375) (.b2 20 201864300000 (-1050658125000)))
      (.b4 22 (-1644616875000) (-596953500000) 19997942250000 163863735750000)))

/-- Balanced binary tree for row `26` of `bpad`. -/
def bpadRow26 : BTree ℤ :=
  .node 13
  (.node 6
    (.node 3 (.node 1 (.leaf 3) (.b2 1 9 (-15))) (.node 4 (.leaf 95) (.b2 4 545 2265)))
    (.node 9
      (.node 7 (.leaf 6365) (.b2 7 35625 89775))
      (.b4 9 340200 1224720 (-7610760) 16008840)))
  (.node 20
    (.node 16
      (.node 14 (.leaf 65362140) (.b2 14 174476430 (-1178128395)))
      (.b4 16 115289185 4408651335 14585762895 (-134754448125)))
    (.node 23
      (.node 21 (.leaf (-11659484375)) (.b2 21 577217265625 5511587812500))
      (.b4 23 4437221250000 8383303500000 8834512500000 385716656160000)))

/-- Balanced binary tree for row `27` of `bpad`. -/
def bpadRow27 : BTree ℤ :=
  .node 14
  (.node 7
    (.node 3 (.node 1 (.leaf 1) (.b2 1 11 40)) (.b4 3 30 780 3740 35340))
    (.node 10
      (.node 8 (.leaf (-64980)) (.b2 8 (-23490) 447120))
      (.b4 10 3849120 4199040 13646880 37558080)))
  (.node 21
    (.node 17
      (.node 15 (.leaf 367455690) (.b2 15 824109615 (-3064303880)))
      (.b4 17 4352591430 31593224025 72524753125 (-394015703125)))
    (.node 24
      (.node 22 (.leaf 212648046875) (.b2 22 2795100000000 4807572000000))
      (.b4 24 10252027500000 18705208500000 51927658200000 770846297760000)))

/-- Balanced binary tree for row `28` of `bpad`. -/
def bpadRow28 : BTree ℤ :=
  .node 14
  (.node 7
    (.node 3 (.node 1 (.leaf 2) (.b2 1 4 40)) (.b4 3 200 (-25) 2815 35340))
    (.node 10
      (.node 8 (.leaf 10260) (.b2 8 (-235710) 22680))
      (.b4 10 3440880 8922960 (-38316240) 903960)))
  (.node 21
    (.node 17
      (.node 15 (.leaf 324078570) (.b2 15 576462195 1106390780))
      (.b4 17 3529821680 30747449150 80562556250 208819531250))
    (.node 25
      (.b4 21 (-996170312500) 1505693750000 4755663000000 11990979000000)
      (.b4 25 32954229000000 (-68541333300000) 159554791440000 1450108915200000)))

/-- Balanced binary tree for row `29` of `bpad`. -/
def bpadRow29 : BTree ℤ :=
  .node 15
  (.node 7
    (.node 3 (.node 1 (.leaf 2) (.b2 1 16 20)) (.b4 3 100 400 (-2360) 6365))
    (.b8 7 14725 148725 (-720900) 204120 4199040 4199040 (-124396560) (-24022170)))
  (.node 22
    (.node 18
      (.node 16 (.leaf 481736655) (.b2 16 2218587855 (-13692283165)))
      (.b4 18 (-4021284355) 42077220625 189285593750 174277812500))
    (.node 26
      (.b4 22 353962812500 4229585250000 15339109500000 65830594500000)
      (.b4 26 (-96159309840000) (-130866088320000) 218029125600000 3056053730400000)))

/-- Balanced binary tree for row `30` of `bpad`. -/
def bpadRow30 : BTree ℤ :=
  .node 15
  (.node 7
    (.node 3 (.node 1 (.leaf 3) (.b2 1 9 20)) (.b4 3 100 400 1520 (-10355)))
    (.b8 7 18905 89550 (-777600) 933120 4199040 (-35954280) (-22030380) 161641980))
  (.node 23
    (.node 19
      (.b4 15 675517680 558088905 4441562125 19877543620)
      (.b4 19 53326938500 (-409008737500) 174277812500 5511587812500))
    (.node 27
      (.b4 23 4437221250000 8383303500000 8834512500000 102083426280000)
      (.b4 27 61829935200000 101726539200000 38811960000000 6621107733504000)))

/-- Balanced binary tree for row `31` of `bpad`. -/
def bpadRow31 : BTree ℤ :=
  .node 16
  (.node 8
    (.b8 0 1 11 5 195 945 7665 14440 35340)
    (.b8 8 309555 547560 (-2507760) 1837080 11284920 (-125548380) 31030290 270602415))
  (.node 24
    (.node 20
      (.b4 16 3727286420 3365267730 18576452400 105869857500)
      (.b4 20 238438062500 (-996170312500) 2795100000000 4807572000000))
    (.node 28
      (.b4 24 10252027500000 18705208500000 40010295600000 73319843520000)
      (.b4 28 138421483200000 174865521600000 681189886080000 12916189186560000)))

end Wow284.Induced42

end

end Papers.wow284
