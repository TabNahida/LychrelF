# Lychrel numbers by base

**English** · [简体中文](bases.zh-CN.md)

[Project](../README.md) · [Results](results.md) · [Proof replay](verified/README.md)

**222 distinct bases** have an explicit example in the two lists below.
The [209 kernel-checked seeds](#kernel-checked-seeds) include 72 odd bases.
The [13 further constructions](#four-step-constructions) are in even bases.
Separately, for **every** $b=2^m$ with $m\ge1$, the integer $b^4+b^3-2$
[works in that base](power-entrance.md). The lists include 2, 4, 8 and 16
from that infinite family of bases.

All listed starting values avoid palindromes from time zero, so they also
satisfy the [positive-time definition](positive-steps.md). A base missing
from these lists may still have Lychrel numbers. In particular there is
no decimal example here.

## How to read the credits

- **★** identifies a construction found in **Tab Ye's LychrelF project**.
  This is a statement about the source of the construction. Priority in the
  literature has not been established.
- **Earlier** means that existence in this base was already described in
  the [sources below](#earlier-work). The particular starting value used
  here can differ from the earlier example.
- **Earlier + ★** highlights a further contribution in a known base. In
  [base 6](base6-orbits.md#4-relation-to-the-known-families) the new codes
  separate trajectories from the six earlier ones. In [base 13](base13-one-run.md)
  four branches classify the shortest one-run returns. In
  [base 146](base146-context-shell-families.md) an asymmetric construction
  gives a family with two parameters. These extensions have their own proofs.
  The table gives one representative per base.

## Kernel-checked seeds

The [catalogue](catalogue-lean.md) selects one example per base from
231 checked witnesses. There are 200 [one-run](ordinary-one-run-families.md)
entries, six [paired](paired-periods.md) entries and three
[reference](reference-proofs.md) entries. These labels describe proof
methods. The credit column records provenance separately.

**Click a base** for its period, entrance time and digit checksum in the
[JSON index](../results/ordinary_catalog.json). **Digits** is the length
in that base. The **return** column gives additions / digits gained by
the repeating pattern. The numbers themselves grow. Periods and seed
lengths are properties of the listed constructions, with no general
minimality claim. The last column links each Lean statement.

To read the actual digits of a seed, run the first command below with
the desired base. The second checks the [stored digit table](verified/catalogue/starts.tsv).
The table uses decimal values for individual digits, most significant first.
Large files may require downloading or using a local checkout.

```sh
python3 -B scripts/ordinary_catalog.py --base 197
python3 -B scripts/catalogue_digits.py docs/verified/catalogue/starts.tsv --base 197
```

| Base | Credit | Digits | Return | Method | Lean proof |
|---:|---|---:|---:|---|---|
| [2](../results/ordinary_catalog.json#L4) | Earlier | 5 | 4 / 2 | Reference | [base2](verified/catalogue/Seeds02.lean#L16) |
| [3](../results/ordinary_catalog.json#L15) | ★ | 63 | 20 / 12 | Paired | [base3](verified/catalogue/Seeds11.lean#L32) |
| [4](../results/ordinary_catalog.json#L30) | Earlier | 26 | 6 / 3 | One run | [base4](verified/catalogue/Seeds11.lean#L107) |
| [6](../results/ordinary_catalog.json#L43) | Earlier + ★ | 110 | 12 / 6 | Paired | [base6](verified/catalogue/Seeds11.lean#L127) |
| [8](../results/ordinary_catalog.json#L58) | Earlier | 8 | 8 / 2 | Paired | [base8](verified/catalogue/Seeds11.lean#L143) |
| [9](../results/ordinary_catalog.json#L73) | Earlier | 99 | 10 / 4 | Paired | [base9](verified/catalogue/Seeds11.lean#L161) |
| [11](../results/ordinary_catalog.json#L88) | Earlier | 56 | 6 / 2 | Paired | [base11](verified/catalogue/Seeds11.lean#L175) |
| [13](../results/ordinary_catalog.json#L103) | Earlier + ★ | 110 | 10 / 3 | One run | [base13](verified/catalogue/Seeds11.lean#L203) |
| [16](../results/ordinary_catalog.json#L116) | Earlier | 8 | 10 / 2 | Paired | [base16](verified/catalogue/Seeds03.lean#L22) |
| [17](../results/ordinary_catalog.json#L131) | Earlier | 82 | 6 / 2 | Reference | [base17](verified/catalogue/Seeds11.lean#L217) |
| [26](../results/ordinary_catalog.json#L142) | Earlier | 24 | 4 / 2 | Reference | [base26](verified/catalogue/Seeds01.lean#L16) |
| [197](../results/ordinary_catalog.json#L153) | ★ | 378 | 6 / 3 | One run | [base197](verified/catalogue/Seeds10.lean#L24) |
| [2076](../results/ordinary_catalog.json#L166) | ★ | 330 | 4 / 2 | One run | [base2076](verified/catalogue/Seeds11.lean#L229) |
| [2826](../results/ordinary_catalog.json#L179) | ★ | 230 | 4 / 2 | One run | [base2826](verified/catalogue/Seeds11.lean#L241) |
| [3921](../results/ordinary_catalog.json#L192) | ★ | 32 | 3 / 1 | One run | [base3921](verified/catalogue/Seeds11.lean#L255) |
| [4501](../results/ordinary_catalog.json#L205) | ★ | 18 | 8 / 1 | One run | [base4501](verified/catalogue/Seeds11.lean#L279) |
| [4826](../results/ordinary_catalog.json#L218) | ★ | 330 | 4 / 2 | One run | [base4826](verified/catalogue/Seeds11.lean#L291) |
| [6022](../results/ordinary_catalog.json#L231) | ★ | 278 | 6 / 1 | One run | [base6022](verified/catalogue/Seeds02.lean#L42) |
| [9213](../results/ordinary_catalog.json#L244) | ★ | 20 | 3 / 1 | One run | [base9213](verified/catalogue/Seeds05.lean#L18) |
| [11176](../results/ordinary_catalog.json#L257) | ★ | 38 | 4 / 1 | One run | [base11176](verified/catalogue/Seeds11.lean#L307) |
| [11908](../results/ordinary_catalog.json#L270) | ★ | 24 | 6 / 1 | One run | [base11908](verified/catalogue/Seeds11.lean#L327) |
| [20189](../results/ordinary_catalog.json#L283) | ★ | 28 | 3 / 1 | One run | [base20189](verified/catalogue/Seeds11.lean#L341) |
| [25826](../results/ordinary_catalog.json#L296) | ★ | 15,704 | 4 / 2 | One run | [base25826](verified/catalogue/Seeds05.lean#L30) |
| [26076](../results/ordinary_catalog.json#L309) | ★ | 7,448 | 4 / 2 | One run | [base26076](verified/catalogue/Seeds06.lean#L16) |
| [26083](../results/ordinary_catalog.json#L322) | ★ | 134 | 6 / 1 | One run | [base26083](verified/catalogue/Seeds11.lean#L361) |
| [33326](../results/ordinary_catalog.json#L335) | ★ | 46,098 | 4 / 2 | One run | [base33326](verified/catalogue/Seeds01.lean#L28) |
| [34076](../results/ordinary_catalog.json#L348) | ★ | 1,200 | 4 / 2 | One run | [base34076](verified/catalogue/Seeds10.lean#L36) |
| [34742](../results/ordinary_catalog.json#L361) | ★ | 54 | 3 / 1 | One run | [base34742](verified/catalogue/Seeds11.lean#L375) |
| [41576](../results/ordinary_catalog.json#L374) | ★ | 40 | 4 / 1 | One run | [base41576](verified/catalogue/Seeds11.lean#L391) |
| [42326](../results/ordinary_catalog.json#L387) | ★ | 4,768 | 4 / 2 | One run | [base42326](verified/catalogue/Seeds07.lean#L16) |
| [44426](../results/ordinary_catalog.json#L400) | ★ | 15,610 | 4 / 2 | One run | [base44426](verified/catalogue/Seeds06.lean#L28) |
| [44826](../results/ordinary_catalog.json#L413) | ★ | 3,880 | 4 / 2 | One run | [base44826](verified/catalogue/Seeds08.lean#L16) |
| [49201](../results/ordinary_catalog.json#L426) | ★ | 112 | 4 / 1 | One run | [base49201](verified/catalogue/Seeds11.lean#L407) |
| [53876](../results/ordinary_catalog.json#L439) | ★ | 248 | 8 / 1 | One run | [base53876](verified/catalogue/Seeds10.lean#L60) |
| [55076](../results/ordinary_catalog.json#L452) | ★ | 10,066 | 4 / 2 | One run | [base55076](verified/catalogue/Seeds04.lean#L16) |
| [56076](../results/ordinary_catalog.json#L465) | ★ | 26,416 | 4 / 2 | One run | [base56076](verified/catalogue/Seeds03.lean#L34) |
| [59201](../results/ordinary_catalog.json#L478) | ★ | 17,170 | 4 / 2 | One run | [base59201](verified/catalogue/Seeds04.lean#L28) |
| [59576](../results/ordinary_catalog.json#L491) | ★ | 91,374 | 4 / 2 | One run | [base59576](verified/catalogue/Seeds00.lean#L16) |
| [61326](../results/ordinary_catalog.json#L504) | ★ | 3,326 | 4 / 2 | One run | [base61326](verified/catalogue/Seeds08.lean#L28) |
| [64076](../results/ordinary_catalog.json#L517) | ★ | 982 | 4 / 2 | One run | [base64076](verified/catalogue/Seeds10.lean#L72) |
| [65201](../results/ordinary_catalog.json#L530) | ★ | 19,836 | 4 / 2 | One run | [base65201](verified/catalogue/Seeds03.lean#L46) |
| [70326](../results/ordinary_catalog.json#L543) | ★ | 14,480 | 4 / 2 | One run | [base70326](verified/catalogue/Seeds02.lean#L54) |
| [73326](../results/ordinary_catalog.json#L556) | ★ | 17,428 | 4 / 2 | One run | [base73326](verified/catalogue/Seeds04.lean#L40) |
| [73999](../results/ordinary_catalog.json#L569) | ★ | 234 | 4 / 1 | One run | [base73999](verified/catalogue/Seeds11.lean#L423) |
| [76501](../results/ordinary_catalog.json#L582) | ★ | 7,928 | 4 / 2 | One run | [base76501](verified/catalogue/Seeds06.lean#L40) |
| [77326](../results/ordinary_catalog.json#L595) | ★ | 1,652 | 4 / 2 | One run | [base77326](verified/catalogue/Seeds07.lean#L28) |
| [80076](../results/ordinary_catalog.json#L608) | ★ | 32,176 | 4 / 2 | One run | [base80076](verified/catalogue/Seeds02.lean#L66) |
| [84576](../results/ordinary_catalog.json#L621) | ★ | 3,228 | 4 / 2 | One run | [base84576](verified/catalogue/Seeds08.lean#L40) |
| [94076](../results/ordinary_catalog.json#L634) | ★ | 5,320 | 4 / 2 | One run | [base94076](verified/catalogue/Seeds07.lean#L40) |
| [94951](../results/ordinary_catalog.json#L647) | ★ | 68 | 4 / 1 | One run | [base94951](verified/catalogue/Seeds11.lean#L439) |
| [99326](../results/ordinary_catalog.json#L660) | ★ | 3,284 | 4 / 2 | One run | [base99326](verified/catalogue/Seeds08.lean#L52) |
| [134898](../results/ordinary_catalog.json#L673) | ★ | 112 | 3 / 1 | One run | [base134898](verified/catalogue/Seeds11.lean#L453) |
| [140582](../results/ordinary_catalog.json#L686) | ★ | 32 | 3 / 1 | One run | [base140582](verified/catalogue/Seeds11.lean#L467) |
| [142493](../results/ordinary_catalog.json#L699) | ★ | 96 | 3 / 1 | One run | [base142493](verified/catalogue/Seeds11.lean#L481) |
| [222069](../results/ordinary_catalog.json#L712) | ★ | 98 | 3 / 1 | One run | [base222069](verified/catalogue/Seeds11.lean#L495) |
| [228826](../results/ordinary_catalog.json#L725) | ★ | 756 | 6 / 1 | One run | [base228826](verified/catalogue/Seeds09.lean#L24) |
| [284789](../results/ordinary_catalog.json#L738) | ★ | 226 | 3 / 1 | One run | [base284789](verified/catalogue/Seeds11.lean#L509) |
| [330114](../results/ordinary_catalog.json#L751) | ★ | 156 | 3 / 1 | One run | [base330114](verified/catalogue/Seeds11.lean#L523) |
| [381858](../results/ordinary_catalog.json#L764) | ★ | 82 | 3 / 1 | One run | [base381858](verified/catalogue/Seeds11.lean#L537) |
| [516657](../results/ordinary_catalog.json#L777) | ★ | 152 | 3 / 1 | One run | [base516657](verified/catalogue/Seeds11.lean#L551) |
| [541010](../results/ordinary_catalog.json#L790) | ★ | 74 | 3 / 1 | One run | [base541010](verified/catalogue/Seeds11.lean#L565) |
| [567617](../results/ordinary_catalog.json#L803) | ★ | 92 | 3 / 1 | One run | [base567617](verified/catalogue/Seeds11.lean#L579) |
| [1589757](../results/ordinary_catalog.json#L816) | ★ | 94 | 3 / 1 | One run | [base1589757](verified/catalogue/Seeds11.lean#L593) |
| [1622342](../results/ordinary_catalog.json#L829) | ★ | 54 | 3 / 1 | One run | [base1622342](verified/catalogue/Seeds11.lean#L607) |
| [1634662](../results/ordinary_catalog.json#L842) | ★ | 272 | 5 / 1 | One run | [base1634662](verified/catalogue/Seeds11.lean#L625) |
| [1826084](../results/ordinary_catalog.json#L855) | ★ | 24 | 3 / 1 | One run | [base1826084](verified/catalogue/Seeds11.lean#L639) |
| [1965246](../results/ordinary_catalog.json#L868) | ★ | 114 | 5 / 1 | One run | [base1965246](verified/catalogue/Seeds11.lean#L657) |
| [2108226](../results/ordinary_catalog.json#L881) | ★ | 72 | 3 / 1 | One run | [base2108226](verified/catalogue/Seeds11.lean#L671) |
| [2293446](../results/ordinary_catalog.json#L894) | ★ | 462 | 3 / 1 | One run | [base2293446](verified/catalogue/Seeds11.lean#L685) |
| [2555988](../results/ordinary_catalog.json#L907) | ★ | 130 | 3 / 1 | One run | [base2555988](verified/catalogue/Seeds08.lean#L66) |
| [2589602](../results/ordinary_catalog.json#L920) | ★ | 668 | 3 / 1 | One run | [base2589602](verified/catalogue/Seeds10.lean#L86) |
| [3807938](../results/ordinary_catalog.json#L933) | ★ | 358 | 3 / 1 | One run | [base3807938](verified/catalogue/Seeds11.lean#L699) |
| [4322928](../results/ordinary_catalog.json#L946) | ★ | 472 | 3 / 1 | One run | [base4322928](verified/catalogue/Seeds11.lean#L713) |
| [4707137](../results/ordinary_catalog.json#L959) | ★ | 188 | 3 / 1 | One run | [base4707137](verified/catalogue/Seeds11.lean#L727) |
| [4831989](../results/ordinary_catalog.json#L972) | ★ | 362 | 3 / 1 | One run | [base4831989](verified/catalogue/Seeds11.lean#L741) |
| [6077765](../results/ordinary_catalog.json#L985) | ★ | 48 | 3 / 1 | One run | [base6077765](verified/catalogue/Seeds11.lean#L755) |
| [6692421](../results/ordinary_catalog.json#L998) | ★ | 256 | 3 / 1 | One run | [base6692421](verified/catalogue/Seeds11.lean#L769) |
| [6915665](../results/ordinary_catalog.json#L1011) | ★ | 98 | 3 / 1 | One run | [base6915665](verified/catalogue/Seeds11.lean#L783) |
| [6994212](../results/ordinary_catalog.json#L1024) | ★ | 1,292 | 3 / 1 | One run | [base6994212](verified/catalogue/Seeds10.lean#L100) |
| [8163842](../results/ordinary_catalog.json#L1037) | ★ | 240 | 3 / 1 | One run | [base8163842](verified/catalogue/Seeds11.lean#L797) |
| [8308784](../results/ordinary_catalog.json#L1050) | ★ | 254 | 3 / 1 | One run | [base8308784](verified/catalogue/Seeds11.lean#L811) |
| [8795648](../results/ordinary_catalog.json#L1063) | ★ | 250 | 3 / 1 | One run | [base8795648](verified/catalogue/Seeds11.lean#L825) |
| [9355277](../results/ordinary_catalog.json#L1076) | ★ | 256 | 3 / 1 | One run | [base9355277](verified/catalogue/Seeds11.lean#L839) |
| [9787604](../results/ordinary_catalog.json#L1089) | ★ | 74 | 3 / 1 | One run | [base9787604](verified/catalogue/Seeds11.lean#L853) |
| [11249862](../results/ordinary_catalog.json#L1102) | ★ | 912 | 3 / 1 | One run | [base11249862](verified/catalogue/Seeds10.lean#L114) |
| [12152589](../results/ordinary_catalog.json#L1115) | ★ | 550 | 3 / 1 | One run | [base12152589](verified/catalogue/Seeds11.lean#L867) |
| [12845841](../results/ordinary_catalog.json#L1128) | ★ | 328 | 3 / 1 | One run | [base12845841](verified/catalogue/Seeds10.lean#L128) |
| [13958141](../results/ordinary_catalog.json#L1141) | ★ | 276 | 3 / 1 | One run | [base13958141](verified/catalogue/Seeds11.lean#L881) |
| [19033169](../results/ordinary_catalog.json#L1154) | ★ | 222 | 3 / 1 | One run | [base19033169](verified/catalogue/Seeds11.lean#L895) |
| [19709957](../results/ordinary_catalog.json#L1167) | ★ | 242 | 3 / 1 | One run | [base19709957](verified/catalogue/Seeds11.lean#L909) |
| [20558000](../results/ordinary_catalog.json#L1180) | ★ | 452 | 3 / 1 | One run | [base20558000](verified/catalogue/Seeds11.lean#L923) |
| [23298374](../results/ordinary_catalog.json#L1193) | ★ | 66 | 3 / 1 | One run | [base23298374](verified/catalogue/Seeds11.lean#L937) |
| [25347309](../results/ordinary_catalog.json#L1206) | ★ | 592 | 3 / 1 | One run | [base25347309](verified/catalogue/Seeds09.lean#L38) |
| [26448486](../results/ordinary_catalog.json#L1219) | ★ | 294 | 3 / 1 | One run | [base26448486](verified/catalogue/Seeds11.lean#L951) |
| [27230918](../results/ordinary_catalog.json#L1232) | ★ | 502 | 3 / 1 | One run | [base27230918](verified/catalogue/Seeds11.lean#L965) |
| [29107814](../results/ordinary_catalog.json#L1245) | ★ | 66 | 3 / 1 | One run | [base29107814](verified/catalogue/Seeds11.lean#L979) |
| [29257313](../results/ordinary_catalog.json#L1258) | ★ | 220 | 3 / 1 | One run | [base29257313](verified/catalogue/Seeds11.lean#L993) |
| [36419153](../results/ordinary_catalog.json#L1271) | ★ | 246 | 3 / 1 | One run | [base36419153](verified/catalogue/Seeds11.lean#L1007) |
| [39095925](../results/ordinary_catalog.json#L1284) | ★ | 516 | 3 / 1 | One run | [base39095925](verified/catalogue/Seeds11.lean#L1021) |
| [39130274](../results/ordinary_catalog.json#L1297) | ★ | 102 | 3 / 1 | One run | [base39130274](verified/catalogue/Seeds11.lean#L1035) |
| [39896340](../results/ordinary_catalog.json#L1310) | ★ | 814 | 3 / 1 | One run | [base39896340](verified/catalogue/Seeds03.lean#L60) |
| [41137314](../results/ordinary_catalog.json#L1323) | ★ | 1,386 | 3 / 1 | One run | [base41137314](verified/catalogue/Seeds09.lean#L52) |
| [41327826](../results/ordinary_catalog.json#L1336) | ★ | 1,322 | 3 / 1 | One run | [base41327826](verified/catalogue/Seeds09.lean#L66) |
| [44161202](../results/ordinary_catalog.json#L1349) | ★ | 564 | 3 / 1 | One run | [base44161202](verified/catalogue/Seeds11.lean#L1049) |
| [47574542](../results/ordinary_catalog.json#L1362) | ★ | 954 | 3 / 1 | One run | [base47574542](verified/catalogue/Seeds10.lean#L142) |
| [49711628](../results/ordinary_catalog.json#L1375) | ★ | 380 | 3 / 1 | One run | [base49711628](verified/catalogue/Seeds11.lean#L1063) |
| [60277890](../results/ordinary_catalog.json#L1388) | ★ | 1,918 | 3 / 1 | One run | [base60277890](verified/catalogue/Seeds09.lean#L80) |
| [61766853](../results/ordinary_catalog.json#L1401) | ★ | 404 | 3 / 1 | One run | [base61766853](verified/catalogue/Seeds11.lean#L1077) |
| [62554038](../results/ordinary_catalog.json#L1414) | ★ | 1,558 | 3 / 1 | One run | [base62554038](verified/catalogue/Seeds09.lean#L94) |
| [64804853](../results/ordinary_catalog.json#L1427) | ★ | 496 | 3 / 1 | One run | [base64804853](verified/catalogue/Seeds11.lean#L1091) |
| [65493744](../results/ordinary_catalog.json#L1440) | ★ | 1,352 | 3 / 1 | One run | [base65493744](verified/catalogue/Seeds09.lean#L108) |
| [76944260](../results/ordinary_catalog.json#L1453) | ★ | 1,996 | 3 / 1 | One run | [base76944260](verified/catalogue/Seeds09.lean#L122) |
| [80944070](../results/ordinary_catalog.json#L1466) | ★ | 44 | 5 / 1 | One run | [base80944070](verified/catalogue/Seeds11.lean#L1109) |
| [82435200](../results/ordinary_catalog.json#L1479) | ★ | 888 | 3 / 1 | One run | [base82435200](verified/catalogue/Seeds10.lean#L156) |
| [83568962](../results/ordinary_catalog.json#L1492) | ★ | 214 | 3 / 1 | One run | [base83568962](verified/catalogue/Seeds11.lean#L1123) |
| [92760333](../results/ordinary_catalog.json#L1505) | ★ | 658 | 3 / 1 | One run | [base92760333](verified/catalogue/Seeds10.lean#L170) |
| [96200966](../results/ordinary_catalog.json#L1518) | ★ | 222 | 3 / 1 | One run | [base96200966](verified/catalogue/Seeds11.lean#L1137) |
| [97807088](../results/ordinary_catalog.json#L1531) | ★ | 726 | 3 / 1 | One run | [base97807088](verified/catalogue/Seeds10.lean#L184) |
| [101403933](../results/ordinary_catalog.json#L1544) | ★ | 526 | 3 / 1 | One run | [base101403933](verified/catalogue/Seeds11.lean#L1151) |
| [101793777](../results/ordinary_catalog.json#L1557) | ★ | 1,614 | 3 / 1 | One run | [base101793777](verified/catalogue/Seeds09.lean#L136) |
| [102832724](../results/ordinary_catalog.json#L1570) | ★ | 1,166 | 3 / 1 | One run | [base102832724](verified/catalogue/Seeds10.lean#L198) |
| [105182274](../results/ordinary_catalog.json#L1583) | ★ | 150 | 3 / 1 | One run | [base105182274](verified/catalogue/Seeds11.lean#L1165) |
| [106862240](../results/ordinary_catalog.json#L1596) | ★ | 88 | 5 / 1 | One run | [base106862240](verified/catalogue/Seeds11.lean#L1183) |
| [107812545](../results/ordinary_catalog.json#L1609) | ★ | 984 | 3 / 1 | One run | [base107812545](verified/catalogue/Seeds10.lean#L212) |
| [108527700](../results/ordinary_catalog.json#L1622) | ★ | 2,074 | 3 / 1 | One run | [base108527700](verified/catalogue/Seeds08.lean#L80) |
| [112537713](../results/ordinary_catalog.json#L1635) | ★ | 1,130 | 3 / 1 | One run | [base112537713](verified/catalogue/Seeds10.lean#L226) |
| [116126718](../results/ordinary_catalog.json#L1648) | ★ | 3,470 | 3 / 1 | One run | [base116126718](verified/catalogue/Seeds07.lean#L54) |
| [119307504](../results/ordinary_catalog.json#L1661) | ★ | 954 | 3 / 1 | One run | [base119307504](verified/catalogue/Seeds10.lean#L240) |
| [121687238](../results/ordinary_catalog.json#L1674) | ★ | 374 | 3 / 1 | One run | [base121687238](verified/catalogue/Seeds11.lean#L1197) |
| [122286165](../results/ordinary_catalog.json#L1687) | ★ | 1,604 | 3 / 1 | One run | [base122286165](verified/catalogue/Seeds09.lean#L150) |
| [127957278](../results/ordinary_catalog.json#L1700) | ★ | 1,072 | 3 / 1 | One run | [base127957278](verified/catalogue/Seeds10.lean#L254) |
| [137412465](../results/ordinary_catalog.json#L1713) | ★ | 96 | 3 / 1 | One run | [base137412465](verified/catalogue/Seeds11.lean#L1211) |
| [137488758](../results/ordinary_catalog.json#L1726) | ★ | 2,832 | 3 / 1 | One run | [base137488758](verified/catalogue/Seeds07.lean#L68) |
| [142098482](../results/ordinary_catalog.json#L1739) | ★ | 338 | 3 / 1 | One run | [base142098482](verified/catalogue/Seeds11.lean#L1225) |
| [147149696](../results/ordinary_catalog.json#L1752) | ★ | 918 | 3 / 1 | One run | [base147149696](verified/catalogue/Seeds01.lean#L42) |
| [149063636](../results/ordinary_catalog.json#L1765) | ★ | 1,214 | 3 / 1 | One run | [base149063636](verified/catalogue/Seeds10.lean#L268) |
| [151756529](../results/ordinary_catalog.json#L1778) | ★ | 636 | 3 / 1 | One run | [base151756529](verified/catalogue/Seeds10.lean#L282) |
| [152362806](../results/ordinary_catalog.json#L1791) | ★ | 428 | 3 / 1 | One run | [base152362806](verified/catalogue/Seeds11.lean#L1239) |
| [172826480](../results/ordinary_catalog.json#L1804) | ★ | 570 | 3 / 1 | One run | [base172826480](verified/catalogue/Seeds11.lean#L1253) |
| [183433412](../results/ordinary_catalog.json#L1817) | ★ | 698 | 3 / 1 | One run | [base183433412](verified/catalogue/Seeds05.lean#L44) |
| [187354784](../results/ordinary_catalog.json#L1830) | ★ | 224 | 3 / 1 | One run | [base187354784](verified/catalogue/Seeds11.lean#L1267) |
| [194752118](../results/ordinary_catalog.json#L1843) | ★ | 854 | 3 / 1 | One run | [base194752118](verified/catalogue/Seeds10.lean#L296) |
| [198609153](../results/ordinary_catalog.json#L1856) | ★ | 316 | 3 / 1 | One run | [base198609153](verified/catalogue/Seeds11.lean#L1281) |
| [203532869](../results/ordinary_catalog.json#L1869) | ★ | 44 | 3 / 1 | One run | [base203532869](verified/catalogue/Seeds11.lean#L1295) |
| [204327110](../results/ordinary_catalog.json#L1882) | ★ | 200 | 3 / 1 | One run | [base204327110](verified/catalogue/Seeds11.lean#L1309) |
| [212128449](../results/ordinary_catalog.json#L1895) | ★ | 1,952 | 3 / 1 | One run | [base212128449](verified/catalogue/Seeds09.lean#L164) |
| [232967543](../results/ordinary_catalog.json#L1908) | ★ | 826 | 5 / 1 | One run | [base232967543](verified/catalogue/Seeds09.lean#L182) |
| [250745153](../results/ordinary_catalog.json#L1921) | ★ | 650 | 3 / 1 | One run | [base250745153](verified/catalogue/Seeds10.lean#L310) |
| [259294722](../results/ordinary_catalog.json#L1934) | ★ | 5,436 | 3 / 1 | One run | [base259294722](verified/catalogue/Seeds05.lean#L58) |
| [283842546](../results/ordinary_catalog.json#L1947) | ★ | 738 | 3 / 1 | One run | [base283842546](verified/catalogue/Seeds10.lean#L324) |
| [305775681](../results/ordinary_catalog.json#L1960) | ★ | 636 | 3 / 1 | One run | [base305775681](verified/catalogue/Seeds10.lean#L338) |
| [309231798](../results/ordinary_catalog.json#L1973) | ★ | 2,140 | 3 / 1 | One run | [base309231798](verified/catalogue/Seeds08.lean#L94) |
| [309560000](../results/ordinary_catalog.json#L1986) | ★ | 578 | 3 / 1 | One run | [base309560000](verified/catalogue/Seeds10.lean#L352) |
| [312310517](../results/ordinary_catalog.json#L1999) | ★ | 896 | 3 / 1 | One run | [base312310517](verified/catalogue/Seeds10.lean#L366) |
| [331013568](../results/ordinary_catalog.json#L2012) | ★ | 1,214 | 5 / 1 | One run | [base331013568](verified/catalogue/Seeds08.lean#L112) |
| [335098065](../results/ordinary_catalog.json#L2025) | ★ | 898 | 3 / 1 | One run | [base335098065](verified/catalogue/Seeds10.lean#L380) |
| [338913254](../results/ordinary_catalog.json#L2038) | ★ | 1,242 | 3 / 1 | One run | [base338913254](verified/catalogue/Seeds10.lean#L394) |
| [347668868](../results/ordinary_catalog.json#L2051) | ★ | 2,104 | 3 / 1 | One run | [base347668868](verified/catalogue/Seeds08.lean#L126) |
| [349771997](../results/ordinary_catalog.json#L2064) | ★ | 442 | 3 / 1 | One run | [base349771997](verified/catalogue/Seeds11.lean#L1323) |
| [350089566](../results/ordinary_catalog.json#L2077) | ★ | 1,474 | 3 / 1 | One run | [base350089566](verified/catalogue/Seeds09.lean#L196) |
| [358967778](../results/ordinary_catalog.json#L2090) | ★ | 510 | 3 / 1 | One run | [base358967778](verified/catalogue/Seeds11.lean#L1337) |
| [374636018](../results/ordinary_catalog.json#L2103) | ★ | 680 | 3 / 1 | One run | [base374636018](verified/catalogue/Seeds10.lean#L408) |
| [375604160](../results/ordinary_catalog.json#L2116) | ★ | 1,050 | 3 / 1 | One run | [base375604160](verified/catalogue/Seeds10.lean#L422) |
| [379730940](../results/ordinary_catalog.json#L2129) | ★ | 2,076 | 3 / 1 | One run | [base379730940](verified/catalogue/Seeds08.lean#L140) |
| [387621312](../results/ordinary_catalog.json#L2142) | ★ | 5,250 | 3 / 1 | One run | [base387621312](verified/catalogue/Seeds06.lean#L54) |
| [397299057](../results/ordinary_catalog.json#L2155) | ★ | 3,726 | 3 / 1 | One run | [base397299057](verified/catalogue/Seeds07.lean#L82) |
| [411125730](../results/ordinary_catalog.json#L2168) | ★ | 258 | 3 / 1 | One run | [base411125730](verified/catalogue/Seeds11.lean#L1351) |
| [422633037](../results/ordinary_catalog.json#L2181) | ★ | 2,626 | 3 / 1 | One run | [base422633037](verified/catalogue/Seeds08.lean#L154) |
| [438406279](../results/ordinary_catalog.json#L2194) | ★ | 764 | 5 / 1 | One run | [base438406279](verified/catalogue/Seeds10.lean#L440) |
| [451315040](../results/ordinary_catalog.json#L2207) | ★ | 1,924 | 3 / 1 | One run | [base451315040](verified/catalogue/Seeds09.lean#L210) |
| [454327805](../results/ordinary_catalog.json#L2220) | ★ | 530 | 3 / 1 | One run | [base454327805](verified/catalogue/Seeds06.lean#L68) |
| [455174133](../results/ordinary_catalog.json#L2233) | ★ | 962 | 3 / 1 | One run | [base455174133](verified/catalogue/Seeds10.lean#L454) |
| [465124416](../results/ordinary_catalog.json#L2246) | ★ | 1,342 | 3 / 1 | One run | [base465124416](verified/catalogue/Seeds09.lean#L224) |
| [514639553](../results/ordinary_catalog.json#L2259) | ★ | 770 | 3 / 1 | One run | [base514639553](verified/catalogue/Seeds10.lean#L468) |
| [514668512](../results/ordinary_catalog.json#L2272) | ★ | 128 | 3 / 1 | One run | [base514668512](verified/catalogue/Seeds11.lean#L1365) |
| [514960944](../results/ordinary_catalog.json#L2285) | ★ | 1,082 | 3 / 1 | One run | [base514960944](verified/catalogue/Seeds10.lean#L482) |
| [527705282](../results/ordinary_catalog.json#L2298) | ★ | 810 | 5 / 1 | One run | [base527705282](verified/catalogue/Seeds09.lean#L242) |
| [528985038](../results/ordinary_catalog.json#L2311) | ★ | 174 | 3 / 1 | One run | [base528985038](verified/catalogue/Seeds11.lean#L1379) |
| [536063186](../results/ordinary_catalog.json#L2324) | ★ | 1,356 | 3 / 1 | One run | [base536063186](verified/catalogue/Seeds09.lean#L256) |
| [557931102](../results/ordinary_catalog.json#L2337) | ★ | 294 | 3 / 1 | One run | [base557931102](verified/catalogue/Seeds11.lean#L1393) |
| [559644044](../results/ordinary_catalog.json#L2350) | ★ | 76 | 3 / 1 | One run | [base559644044](verified/catalogue/Seeds11.lean#L1407) |
| [591475326](../results/ordinary_catalog.json#L2363) | ★ | 2,510 | 3 / 1 | One run | [base591475326](verified/catalogue/Seeds08.lean#L168) |
| [592279808](../results/ordinary_catalog.json#L2376) | ★ | 124 | 3 / 1 | One run | [base592279808](verified/catalogue/Seeds11.lean#L1421) |
| [605430624](../results/ordinary_catalog.json#L2389) | ★ | 3,802 | 3 / 1 | One run | [base605430624](verified/catalogue/Seeds07.lean#L96) |
| [606854417](../results/ordinary_catalog.json#L2402) | ★ | 144 | 3 / 1 | One run | [base606854417](verified/catalogue/Seeds11.lean#L1435) |
| [608818487](../results/ordinary_catalog.json#L2415) | ★ | 38 | 5 / 1 | One run | [base608818487](verified/catalogue/Seeds11.lean#L1453) |
| [609562598](../results/ordinary_catalog.json#L2428) | ★ | 2,018 | 3 / 1 | One run | [base609562598](verified/catalogue/Seeds09.lean#L270) |
| [631031262](../results/ordinary_catalog.json#L2441) | ★ | 1,302 | 3 / 1 | One run | [base631031262](verified/catalogue/Seeds10.lean#L496) |
| [642589872](../results/ordinary_catalog.json#L2454) | ★ | 582 | 3 / 1 | One run | [base642589872](verified/catalogue/Seeds10.lean#L510) |
| [657305601](../results/ordinary_catalog.json#L2467) | ★ | 148 | 3 / 1 | One run | [base657305601](verified/catalogue/Seeds11.lean#L1467) |
| [662778637](../results/ordinary_catalog.json#L2480) | ★ | 1,222 | 5 / 1 | One run | [base662778637](verified/catalogue/Seeds08.lean#L186) |
| [664305666](../results/ordinary_catalog.json#L2493) | ★ | 162 | 5 / 1 | One run | [base664305666](verified/catalogue/Seeds11.lean#L1485) |
| [668307522](../results/ordinary_catalog.json#L2506) | ★ | 1,320 | 3 / 1 | One run | [base668307522](verified/catalogue/Seeds09.lean#L284) |
| [713668929](../results/ordinary_catalog.json#L2519) | ★ | 246 | 3 / 1 | One run | [base713668929](verified/catalogue/Seeds11.lean#L1499) |
| [714702192](../results/ordinary_catalog.json#L2532) | ★ | 5,224 | 3 / 1 | One run | [base714702192](verified/catalogue/Seeds06.lean#L82) |
| [716340017](../results/ordinary_catalog.json#L2545) | ★ | 550 | 3 / 1 | One run | [base716340017](verified/catalogue/Seeds11.lean#L1513) |
| [728536901](../results/ordinary_catalog.json#L2558) | ★ | 1,014 | 3 / 1 | One run | [base728536901](verified/catalogue/Seeds10.lean#L524) |
| [746524982](../results/ordinary_catalog.json#L2571) | ★ | 1,534 | 5 / 1 | One run | [base746524982](verified/catalogue/Seeds08.lean#L204) |
| [750044912](../results/ordinary_catalog.json#L2584) | ★ | 1,884 | 3 / 1 | One run | [base750044912](verified/catalogue/Seeds04.lean#L54) |
| [762069953](../results/ordinary_catalog.json#L2597) | ★ | 1,340 | 3 / 1 | One run | [base762069953](verified/catalogue/Seeds09.lean#L298) |
| [771164598](../results/ordinary_catalog.json#L2610) | ★ | 340 | 3 / 1 | One run | [base771164598](verified/catalogue/Seeds11.lean#L1527) |
| [808398326](../results/ordinary_catalog.json#L2623) | ★ | 1,360 | 3 / 1 | One run | [base808398326](verified/catalogue/Seeds09.lean#L312) |
| [823642961](../results/ordinary_catalog.json#L2636) | ★ | 2,240 | 3 / 1 | One run | [base823642961](verified/catalogue/Seeds08.lean#L218) |
| [830735858](../results/ordinary_catalog.json#L2649) | ★ | 312 | 3 / 1 | One run | [base830735858](verified/catalogue/Seeds11.lean#L1541) |
| [856427538](../results/ordinary_catalog.json#L2662) | ★ | 4,052 | 3 / 1 | One run | [base856427538](verified/catalogue/Seeds05.lean#L72) |
| [919128624](../results/ordinary_catalog.json#L2675) | ★ | 3,638 | 3 / 1 | One run | [base919128624](verified/catalogue/Seeds07.lean#L110) |
| [921026982](../results/ordinary_catalog.json#L2688) | ★ | 3,028 | 3 / 1 | One run | [base921026982](verified/catalogue/Seeds07.lean#L124) |
| [995882126](../results/ordinary_catalog.json#L2701) | ★ | 3,340 | 3 / 1 | One run | [base995882126](verified/catalogue/Seeds07.lean#L138) |
| [5348360272](../results/ordinary_catalog.json#L2714) | ★ | 4,710 | 7 / 1 | One run | [base5348360272](verified/catalogue/Seeds05.lean#L94) |

## Four-step constructions

For each of these 13 bases a word $A_k$ satisfies $T_b^4(A_k)=A_{k+1}$
for every $k\ge1$. All four phases have unequal endpoints. This gives
an infinite orbit from each displayed $A_1$. The evidence consists of
word identities, arithmetic checks and explicit digits. These examples
are outside the 209 Lean seed statements.

| Base | Credit | Digits in $A_1$ | Derivation | Data |
|---:|---|---:|---|---|
| 50 | Earlier | 80 | [Proof](extended-base-shell-families.md) | [Certificate](../results/extended_base_shell_families.json) |
| 98 | Earlier | 89 | [Proof](extended-base-shell-families.md) | [Certificate](../results/extended_base_shell_families.json) |
| 146 | Earlier + ★ | 166 | [Proof](extended-base-shell-families.md) | [Certificate](../results/extended_base_shell_families.json) |
| 950 | ★ | 1,265 | [Proof](discovered-shell-families.md) | [Certificate](../results/discovered_shell_families.json) |
| 1010 | ★ | 1,478 | [Proof](discovered-shell-families.md) | [Certificate](../results/discovered_shell_families.json) |
| 1106 | ★ | 1,095 | [Proof](discovered-shell-families.md) | [Certificate](../results/discovered_shell_families.json) |
| 1286 | ★ | 2,416 | [Proof](base1286-shell-family.md) | [Certificate](../results/base1286_shell_family.json) |
| 1502 | ★ | 1,852 | [Proof](discovered-shell-families.md) | [Certificate](../results/discovered_shell_families.json) |
| 1538 | ★ | 2,039 | [Proof](discovered-shell-families.md) | [Certificate](../results/discovered_shell_families.json) |
| 1634 | ★ | 433 | [Proof](discovered-shell-families.md) | [Certificate](../results/discovered_shell_families.json) |
| 2906 | ★ | 3,740 | [Proof](base2906-smt-family.md) | [Certificate](../results/base2906_shell_family.json) |
| 27026 | ★ | 9,008 | [Proof](parametric-core-layers.md#5-exact-outer-arithmetic-and-the-ordinary-base-27026-family) | [Certificate](../results/parametric_discovered_shell_family.json) |
| 4073906 | ★ | 1,583,958 | [Proof](base4073906-shell-family.md) | [Certificate](../results/base4073906_shell_family.json) |

The [full base-4073906 digit file](../results/base4073906_seed_digits.txt.gz)
has one digit per line. The [separate audit](base4073906-shell-review.md)
explains how to reproduce the certificate. For the other rows look for
`seed_k_1` in the linked JSON file. A returning middle word alone does
not prove existence. For instance [base 52866](terminal-core-centers.md#6-from-a-returning-core-to-an-ordinary-lychrel-family)
fails the required outer equations.

## Earlier work

| Bases | Source and relationship to this index |
|---|---|
| Powers of two | [Early accounts at p196.org](https://p196.org/html/papers3.html) and the [binary proof for 22](https://oeis.org/A058042/a058042.txt). See the [time-zero distinction](positive-steps.md) for base four. |
| 4, 11, 17, 26 | [David Seal's 1996 examples](https://www.mathpages.com/home/dseal.htm). The [reference checks](reference-proofs.md) reproduce the four examples. The selected 17 and 26 entries use these directly. |
| 6 | [Tyler B. Hughes's six trajectories](https://mathdiscoveries.org/results/lychrel-base-6-families) and [other period-12 constructions](https://github.com/dew-web/lychrel-self-similar/blob/main/docs/PRIORITY.md). The [comparison](base6-orbits.md#4-relation-to-the-known-families) explains which codes meet those six paths. |
| 9, 13 | [Base-nine construction](https://github.com/dew-web/lychrel-self-similar/blob/main/base9/RESULT.md) and [central runs in base thirteen](https://doi.org/10.5281/zenodo.25183741). |
| 50, 98, 146 | [Earlier construction by mizopl](https://doi.org/10.5281/zenodo.23468033) and [related examples](https://github.com/dew-web/lychrel-self-similar/blob/main/docs/PRIORITY.md). |

This is a guide to the evidence in LychrelF. Other projects also
[report examples](https://github.com/dew-web/lychrel-self-similar#readme)
in bases **20, 77, 235, 306, 390 and 467**, outside the two lists.
Those external examples are excluded from the counts above.
