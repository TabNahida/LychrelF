# 各进制的利克瑞尔数

[English](bases.md) · **简体中文**

[项目首页](../README.zh-CN.md) · [成果与证明](results.zh-CN.md) · [复现验证](verified/README.zh-CN.md)

下面两张表共列出 **222 个不同的进制**。[209 个经内核核验的起点](#经内核核验的起点)中有 72 个奇数进制，[另外 13 项构造](#四步返回构造)均为偶数进制。另有一个无穷系列的结论，对**每个** $b=2^m$ 且 $m\ge1$，整数 $b^4+b^3-2$ [都满足要求](power-entrance.zh-CN.md)。表中只列出了该系列中的 2、4、8、16。

所有列出的起点从第 0 步起都避开回文，因而也满足[从第 1 步开始检查的定义](positive-steps.zh-CN.md)。未列入表中的进制仍可能存在利克瑞尔数。目前这里没有十进制实例。

## 如何看贡献标记

- **★** 表示 **Tab Ye 在 LychrelF 中找到的构造**。此标记说明构造来源，尚未确立文献首创性。
- **已有** 表示[前人工作](#前人工作)已描述该进制中利克瑞尔数的存在性。这里选取的具体起点可能不同。
- **已有 + ★** 表示该进制已有实例，项目又取得了进一步结果。[六进制](base6-orbits.zh-CN.md#4-与已知族系的关系)的新编码能给出与先前六条轨道分离的轨道。[十三进制](base13-one-run.zh-CN.md)的四个分支给出单段增长最短返回的分类。[146 进制](base146-context-shell-families.zh-CN.md)的非对称构造给出一个双参数族。这些扩展有各自的证明。每个进制在表中只列一个代表。

## 经内核核验的起点

[形式化目录](catalogue-lean.zh-CN.md)从 231 个已经核验的见证中为每个进制选出一个起点。证明方法分为 200 个[单段增长](ordinary-one-run-families.zh-CN.md)、六个[成对增长](paired-periods.zh-CN.md)和三个[已有实例的复核](reference-proofs.zh-CN.md)。贡献列另行说明来源。

点击进制可查看 [JSON 索引](../results/ordinary_catalog.json)中的周期、进入固定模式的步数和数位校验值。**位数**按该进制计算。**返回**表示重复一次模式所需的加法次数与增加的位数。整数本身在增长。周期和起点长度只描述列出的构造，不主张一般意义下的最小性。末列直达相应的 Lean 定理。

以下第一条命令输出起点的数位，修改进制即可查询其他行。第二条核对[存档的数位表](verified/catalogue/starts.tsv)。每个数位用十进制整数表示，从最高位开始排列。大文件可以下载到本地查看。

```sh
python3 -B scripts/ordinary_catalog.py --base 197
python3 -B scripts/catalogue_digits.py docs/verified/catalogue/starts.tsv --base 197
```

| 进制 | 贡献 | 位数 | 返回 | 方法 | Lean 证明 |
|---:|---|---:|---:|---|---|
| [2](../results/ordinary_catalog.json#L4) | 已有 | 5 | 4 / 2 | 复核 | [base2](verified/catalogue/Seeds02.lean#L16) |
| [3](../results/ordinary_catalog.json#L15) | ★ | 63 | 20 / 12 | 成对增长 | [base3](verified/catalogue/Seeds11.lean#L32) |
| [4](../results/ordinary_catalog.json#L30) | 已有 | 26 | 6 / 3 | 单段增长 | [base4](verified/catalogue/Seeds11.lean#L107) |
| [6](../results/ordinary_catalog.json#L43) | 已有 + ★ | 110 | 12 / 6 | 成对增长 | [base6](verified/catalogue/Seeds11.lean#L127) |
| [8](../results/ordinary_catalog.json#L58) | 已有 | 8 | 8 / 2 | 成对增长 | [base8](verified/catalogue/Seeds11.lean#L143) |
| [9](../results/ordinary_catalog.json#L73) | 已有 | 99 | 10 / 4 | 成对增长 | [base9](verified/catalogue/Seeds11.lean#L161) |
| [11](../results/ordinary_catalog.json#L88) | 已有 | 56 | 6 / 2 | 成对增长 | [base11](verified/catalogue/Seeds11.lean#L175) |
| [13](../results/ordinary_catalog.json#L103) | 已有 + ★ | 110 | 10 / 3 | 单段增长 | [base13](verified/catalogue/Seeds11.lean#L203) |
| [16](../results/ordinary_catalog.json#L116) | 已有 | 8 | 10 / 2 | 成对增长 | [base16](verified/catalogue/Seeds03.lean#L22) |
| [17](../results/ordinary_catalog.json#L131) | 已有 | 82 | 6 / 2 | 复核 | [base17](verified/catalogue/Seeds11.lean#L217) |
| [26](../results/ordinary_catalog.json#L142) | 已有 | 24 | 4 / 2 | 复核 | [base26](verified/catalogue/Seeds01.lean#L16) |
| [197](../results/ordinary_catalog.json#L153) | ★ | 378 | 6 / 3 | 单段增长 | [base197](verified/catalogue/Seeds10.lean#L24) |
| [2076](../results/ordinary_catalog.json#L166) | ★ | 330 | 4 / 2 | 单段增长 | [base2076](verified/catalogue/Seeds11.lean#L229) |
| [2826](../results/ordinary_catalog.json#L179) | ★ | 230 | 4 / 2 | 单段增长 | [base2826](verified/catalogue/Seeds11.lean#L241) |
| [3921](../results/ordinary_catalog.json#L192) | ★ | 32 | 3 / 1 | 单段增长 | [base3921](verified/catalogue/Seeds11.lean#L255) |
| [4501](../results/ordinary_catalog.json#L205) | ★ | 18 | 8 / 1 | 单段增长 | [base4501](verified/catalogue/Seeds11.lean#L279) |
| [4826](../results/ordinary_catalog.json#L218) | ★ | 330 | 4 / 2 | 单段增长 | [base4826](verified/catalogue/Seeds11.lean#L291) |
| [6022](../results/ordinary_catalog.json#L231) | ★ | 278 | 6 / 1 | 单段增长 | [base6022](verified/catalogue/Seeds02.lean#L42) |
| [9213](../results/ordinary_catalog.json#L244) | ★ | 20 | 3 / 1 | 单段增长 | [base9213](verified/catalogue/Seeds05.lean#L18) |
| [11176](../results/ordinary_catalog.json#L257) | ★ | 38 | 4 / 1 | 单段增长 | [base11176](verified/catalogue/Seeds11.lean#L307) |
| [11908](../results/ordinary_catalog.json#L270) | ★ | 24 | 6 / 1 | 单段增长 | [base11908](verified/catalogue/Seeds11.lean#L327) |
| [20189](../results/ordinary_catalog.json#L283) | ★ | 28 | 3 / 1 | 单段增长 | [base20189](verified/catalogue/Seeds11.lean#L341) |
| [25826](../results/ordinary_catalog.json#L296) | ★ | 15,704 | 4 / 2 | 单段增长 | [base25826](verified/catalogue/Seeds05.lean#L30) |
| [26076](../results/ordinary_catalog.json#L309) | ★ | 7,448 | 4 / 2 | 单段增长 | [base26076](verified/catalogue/Seeds06.lean#L16) |
| [26083](../results/ordinary_catalog.json#L322) | ★ | 134 | 6 / 1 | 单段增长 | [base26083](verified/catalogue/Seeds11.lean#L361) |
| [33326](../results/ordinary_catalog.json#L335) | ★ | 46,098 | 4 / 2 | 单段增长 | [base33326](verified/catalogue/Seeds01.lean#L28) |
| [34076](../results/ordinary_catalog.json#L348) | ★ | 1,200 | 4 / 2 | 单段增长 | [base34076](verified/catalogue/Seeds10.lean#L36) |
| [34742](../results/ordinary_catalog.json#L361) | ★ | 54 | 3 / 1 | 单段增长 | [base34742](verified/catalogue/Seeds11.lean#L375) |
| [41576](../results/ordinary_catalog.json#L374) | ★ | 40 | 4 / 1 | 单段增长 | [base41576](verified/catalogue/Seeds11.lean#L391) |
| [42326](../results/ordinary_catalog.json#L387) | ★ | 4,768 | 4 / 2 | 单段增长 | [base42326](verified/catalogue/Seeds07.lean#L16) |
| [44426](../results/ordinary_catalog.json#L400) | ★ | 15,610 | 4 / 2 | 单段增长 | [base44426](verified/catalogue/Seeds06.lean#L28) |
| [44826](../results/ordinary_catalog.json#L413) | ★ | 3,880 | 4 / 2 | 单段增长 | [base44826](verified/catalogue/Seeds08.lean#L16) |
| [49201](../results/ordinary_catalog.json#L426) | ★ | 112 | 4 / 1 | 单段增长 | [base49201](verified/catalogue/Seeds11.lean#L407) |
| [53876](../results/ordinary_catalog.json#L439) | ★ | 248 | 8 / 1 | 单段增长 | [base53876](verified/catalogue/Seeds10.lean#L60) |
| [55076](../results/ordinary_catalog.json#L452) | ★ | 10,066 | 4 / 2 | 单段增长 | [base55076](verified/catalogue/Seeds04.lean#L16) |
| [56076](../results/ordinary_catalog.json#L465) | ★ | 26,416 | 4 / 2 | 单段增长 | [base56076](verified/catalogue/Seeds03.lean#L34) |
| [59201](../results/ordinary_catalog.json#L478) | ★ | 17,170 | 4 / 2 | 单段增长 | [base59201](verified/catalogue/Seeds04.lean#L28) |
| [59576](../results/ordinary_catalog.json#L491) | ★ | 91,374 | 4 / 2 | 单段增长 | [base59576](verified/catalogue/Seeds00.lean#L16) |
| [61326](../results/ordinary_catalog.json#L504) | ★ | 3,326 | 4 / 2 | 单段增长 | [base61326](verified/catalogue/Seeds08.lean#L28) |
| [64076](../results/ordinary_catalog.json#L517) | ★ | 982 | 4 / 2 | 单段增长 | [base64076](verified/catalogue/Seeds10.lean#L72) |
| [65201](../results/ordinary_catalog.json#L530) | ★ | 19,836 | 4 / 2 | 单段增长 | [base65201](verified/catalogue/Seeds03.lean#L46) |
| [70326](../results/ordinary_catalog.json#L543) | ★ | 14,480 | 4 / 2 | 单段增长 | [base70326](verified/catalogue/Seeds02.lean#L54) |
| [73326](../results/ordinary_catalog.json#L556) | ★ | 17,428 | 4 / 2 | 单段增长 | [base73326](verified/catalogue/Seeds04.lean#L40) |
| [73999](../results/ordinary_catalog.json#L569) | ★ | 234 | 4 / 1 | 单段增长 | [base73999](verified/catalogue/Seeds11.lean#L423) |
| [76501](../results/ordinary_catalog.json#L582) | ★ | 7,928 | 4 / 2 | 单段增长 | [base76501](verified/catalogue/Seeds06.lean#L40) |
| [77326](../results/ordinary_catalog.json#L595) | ★ | 1,652 | 4 / 2 | 单段增长 | [base77326](verified/catalogue/Seeds07.lean#L28) |
| [80076](../results/ordinary_catalog.json#L608) | ★ | 32,176 | 4 / 2 | 单段增长 | [base80076](verified/catalogue/Seeds02.lean#L66) |
| [84576](../results/ordinary_catalog.json#L621) | ★ | 3,228 | 4 / 2 | 单段增长 | [base84576](verified/catalogue/Seeds08.lean#L40) |
| [94076](../results/ordinary_catalog.json#L634) | ★ | 5,320 | 4 / 2 | 单段增长 | [base94076](verified/catalogue/Seeds07.lean#L40) |
| [94951](../results/ordinary_catalog.json#L647) | ★ | 68 | 4 / 1 | 单段增长 | [base94951](verified/catalogue/Seeds11.lean#L439) |
| [99326](../results/ordinary_catalog.json#L660) | ★ | 3,284 | 4 / 2 | 单段增长 | [base99326](verified/catalogue/Seeds08.lean#L52) |
| [134898](../results/ordinary_catalog.json#L673) | ★ | 112 | 3 / 1 | 单段增长 | [base134898](verified/catalogue/Seeds11.lean#L453) |
| [140582](../results/ordinary_catalog.json#L686) | ★ | 32 | 3 / 1 | 单段增长 | [base140582](verified/catalogue/Seeds11.lean#L467) |
| [142493](../results/ordinary_catalog.json#L699) | ★ | 96 | 3 / 1 | 单段增长 | [base142493](verified/catalogue/Seeds11.lean#L481) |
| [222069](../results/ordinary_catalog.json#L712) | ★ | 98 | 3 / 1 | 单段增长 | [base222069](verified/catalogue/Seeds11.lean#L495) |
| [228826](../results/ordinary_catalog.json#L725) | ★ | 756 | 6 / 1 | 单段增长 | [base228826](verified/catalogue/Seeds09.lean#L24) |
| [284789](../results/ordinary_catalog.json#L738) | ★ | 226 | 3 / 1 | 单段增长 | [base284789](verified/catalogue/Seeds11.lean#L509) |
| [330114](../results/ordinary_catalog.json#L751) | ★ | 156 | 3 / 1 | 单段增长 | [base330114](verified/catalogue/Seeds11.lean#L523) |
| [381858](../results/ordinary_catalog.json#L764) | ★ | 82 | 3 / 1 | 单段增长 | [base381858](verified/catalogue/Seeds11.lean#L537) |
| [516657](../results/ordinary_catalog.json#L777) | ★ | 152 | 3 / 1 | 单段增长 | [base516657](verified/catalogue/Seeds11.lean#L551) |
| [541010](../results/ordinary_catalog.json#L790) | ★ | 74 | 3 / 1 | 单段增长 | [base541010](verified/catalogue/Seeds11.lean#L565) |
| [567617](../results/ordinary_catalog.json#L803) | ★ | 92 | 3 / 1 | 单段增长 | [base567617](verified/catalogue/Seeds11.lean#L579) |
| [1589757](../results/ordinary_catalog.json#L816) | ★ | 94 | 3 / 1 | 单段增长 | [base1589757](verified/catalogue/Seeds11.lean#L593) |
| [1622342](../results/ordinary_catalog.json#L829) | ★ | 54 | 3 / 1 | 单段增长 | [base1622342](verified/catalogue/Seeds11.lean#L607) |
| [1634662](../results/ordinary_catalog.json#L842) | ★ | 272 | 5 / 1 | 单段增长 | [base1634662](verified/catalogue/Seeds11.lean#L625) |
| [1826084](../results/ordinary_catalog.json#L855) | ★ | 24 | 3 / 1 | 单段增长 | [base1826084](verified/catalogue/Seeds11.lean#L639) |
| [1965246](../results/ordinary_catalog.json#L868) | ★ | 114 | 5 / 1 | 单段增长 | [base1965246](verified/catalogue/Seeds11.lean#L657) |
| [2108226](../results/ordinary_catalog.json#L881) | ★ | 72 | 3 / 1 | 单段增长 | [base2108226](verified/catalogue/Seeds11.lean#L671) |
| [2293446](../results/ordinary_catalog.json#L894) | ★ | 462 | 3 / 1 | 单段增长 | [base2293446](verified/catalogue/Seeds11.lean#L685) |
| [2555988](../results/ordinary_catalog.json#L907) | ★ | 130 | 3 / 1 | 单段增长 | [base2555988](verified/catalogue/Seeds08.lean#L66) |
| [2589602](../results/ordinary_catalog.json#L920) | ★ | 668 | 3 / 1 | 单段增长 | [base2589602](verified/catalogue/Seeds10.lean#L86) |
| [3807938](../results/ordinary_catalog.json#L933) | ★ | 358 | 3 / 1 | 单段增长 | [base3807938](verified/catalogue/Seeds11.lean#L699) |
| [4322928](../results/ordinary_catalog.json#L946) | ★ | 472 | 3 / 1 | 单段增长 | [base4322928](verified/catalogue/Seeds11.lean#L713) |
| [4707137](../results/ordinary_catalog.json#L959) | ★ | 188 | 3 / 1 | 单段增长 | [base4707137](verified/catalogue/Seeds11.lean#L727) |
| [4831989](../results/ordinary_catalog.json#L972) | ★ | 362 | 3 / 1 | 单段增长 | [base4831989](verified/catalogue/Seeds11.lean#L741) |
| [6077765](../results/ordinary_catalog.json#L985) | ★ | 48 | 3 / 1 | 单段增长 | [base6077765](verified/catalogue/Seeds11.lean#L755) |
| [6692421](../results/ordinary_catalog.json#L998) | ★ | 256 | 3 / 1 | 单段增长 | [base6692421](verified/catalogue/Seeds11.lean#L769) |
| [6915665](../results/ordinary_catalog.json#L1011) | ★ | 98 | 3 / 1 | 单段增长 | [base6915665](verified/catalogue/Seeds11.lean#L783) |
| [6994212](../results/ordinary_catalog.json#L1024) | ★ | 1,292 | 3 / 1 | 单段增长 | [base6994212](verified/catalogue/Seeds10.lean#L100) |
| [8163842](../results/ordinary_catalog.json#L1037) | ★ | 240 | 3 / 1 | 单段增长 | [base8163842](verified/catalogue/Seeds11.lean#L797) |
| [8308784](../results/ordinary_catalog.json#L1050) | ★ | 254 | 3 / 1 | 单段增长 | [base8308784](verified/catalogue/Seeds11.lean#L811) |
| [8795648](../results/ordinary_catalog.json#L1063) | ★ | 250 | 3 / 1 | 单段增长 | [base8795648](verified/catalogue/Seeds11.lean#L825) |
| [9355277](../results/ordinary_catalog.json#L1076) | ★ | 256 | 3 / 1 | 单段增长 | [base9355277](verified/catalogue/Seeds11.lean#L839) |
| [9787604](../results/ordinary_catalog.json#L1089) | ★ | 74 | 3 / 1 | 单段增长 | [base9787604](verified/catalogue/Seeds11.lean#L853) |
| [11249862](../results/ordinary_catalog.json#L1102) | ★ | 912 | 3 / 1 | 单段增长 | [base11249862](verified/catalogue/Seeds10.lean#L114) |
| [12152589](../results/ordinary_catalog.json#L1115) | ★ | 550 | 3 / 1 | 单段增长 | [base12152589](verified/catalogue/Seeds11.lean#L867) |
| [12845841](../results/ordinary_catalog.json#L1128) | ★ | 328 | 3 / 1 | 单段增长 | [base12845841](verified/catalogue/Seeds10.lean#L128) |
| [13958141](../results/ordinary_catalog.json#L1141) | ★ | 276 | 3 / 1 | 单段增长 | [base13958141](verified/catalogue/Seeds11.lean#L881) |
| [19033169](../results/ordinary_catalog.json#L1154) | ★ | 222 | 3 / 1 | 单段增长 | [base19033169](verified/catalogue/Seeds11.lean#L895) |
| [19709957](../results/ordinary_catalog.json#L1167) | ★ | 242 | 3 / 1 | 单段增长 | [base19709957](verified/catalogue/Seeds11.lean#L909) |
| [20558000](../results/ordinary_catalog.json#L1180) | ★ | 452 | 3 / 1 | 单段增长 | [base20558000](verified/catalogue/Seeds11.lean#L923) |
| [23298374](../results/ordinary_catalog.json#L1193) | ★ | 66 | 3 / 1 | 单段增长 | [base23298374](verified/catalogue/Seeds11.lean#L937) |
| [25347309](../results/ordinary_catalog.json#L1206) | ★ | 592 | 3 / 1 | 单段增长 | [base25347309](verified/catalogue/Seeds09.lean#L38) |
| [26448486](../results/ordinary_catalog.json#L1219) | ★ | 294 | 3 / 1 | 单段增长 | [base26448486](verified/catalogue/Seeds11.lean#L951) |
| [27230918](../results/ordinary_catalog.json#L1232) | ★ | 502 | 3 / 1 | 单段增长 | [base27230918](verified/catalogue/Seeds11.lean#L965) |
| [29107814](../results/ordinary_catalog.json#L1245) | ★ | 66 | 3 / 1 | 单段增长 | [base29107814](verified/catalogue/Seeds11.lean#L979) |
| [29257313](../results/ordinary_catalog.json#L1258) | ★ | 220 | 3 / 1 | 单段增长 | [base29257313](verified/catalogue/Seeds11.lean#L993) |
| [36419153](../results/ordinary_catalog.json#L1271) | ★ | 246 | 3 / 1 | 单段增长 | [base36419153](verified/catalogue/Seeds11.lean#L1007) |
| [39095925](../results/ordinary_catalog.json#L1284) | ★ | 516 | 3 / 1 | 单段增长 | [base39095925](verified/catalogue/Seeds11.lean#L1021) |
| [39130274](../results/ordinary_catalog.json#L1297) | ★ | 102 | 3 / 1 | 单段增长 | [base39130274](verified/catalogue/Seeds11.lean#L1035) |
| [39896340](../results/ordinary_catalog.json#L1310) | ★ | 814 | 3 / 1 | 单段增长 | [base39896340](verified/catalogue/Seeds03.lean#L60) |
| [41137314](../results/ordinary_catalog.json#L1323) | ★ | 1,386 | 3 / 1 | 单段增长 | [base41137314](verified/catalogue/Seeds09.lean#L52) |
| [41327826](../results/ordinary_catalog.json#L1336) | ★ | 1,322 | 3 / 1 | 单段增长 | [base41327826](verified/catalogue/Seeds09.lean#L66) |
| [44161202](../results/ordinary_catalog.json#L1349) | ★ | 564 | 3 / 1 | 单段增长 | [base44161202](verified/catalogue/Seeds11.lean#L1049) |
| [47574542](../results/ordinary_catalog.json#L1362) | ★ | 954 | 3 / 1 | 单段增长 | [base47574542](verified/catalogue/Seeds10.lean#L142) |
| [49711628](../results/ordinary_catalog.json#L1375) | ★ | 380 | 3 / 1 | 单段增长 | [base49711628](verified/catalogue/Seeds11.lean#L1063) |
| [60277890](../results/ordinary_catalog.json#L1388) | ★ | 1,918 | 3 / 1 | 单段增长 | [base60277890](verified/catalogue/Seeds09.lean#L80) |
| [61766853](../results/ordinary_catalog.json#L1401) | ★ | 404 | 3 / 1 | 单段增长 | [base61766853](verified/catalogue/Seeds11.lean#L1077) |
| [62554038](../results/ordinary_catalog.json#L1414) | ★ | 1,558 | 3 / 1 | 单段增长 | [base62554038](verified/catalogue/Seeds09.lean#L94) |
| [64804853](../results/ordinary_catalog.json#L1427) | ★ | 496 | 3 / 1 | 单段增长 | [base64804853](verified/catalogue/Seeds11.lean#L1091) |
| [65493744](../results/ordinary_catalog.json#L1440) | ★ | 1,352 | 3 / 1 | 单段增长 | [base65493744](verified/catalogue/Seeds09.lean#L108) |
| [76944260](../results/ordinary_catalog.json#L1453) | ★ | 1,996 | 3 / 1 | 单段增长 | [base76944260](verified/catalogue/Seeds09.lean#L122) |
| [80944070](../results/ordinary_catalog.json#L1466) | ★ | 44 | 5 / 1 | 单段增长 | [base80944070](verified/catalogue/Seeds11.lean#L1109) |
| [82435200](../results/ordinary_catalog.json#L1479) | ★ | 888 | 3 / 1 | 单段增长 | [base82435200](verified/catalogue/Seeds10.lean#L156) |
| [83568962](../results/ordinary_catalog.json#L1492) | ★ | 214 | 3 / 1 | 单段增长 | [base83568962](verified/catalogue/Seeds11.lean#L1123) |
| [92760333](../results/ordinary_catalog.json#L1505) | ★ | 658 | 3 / 1 | 单段增长 | [base92760333](verified/catalogue/Seeds10.lean#L170) |
| [96200966](../results/ordinary_catalog.json#L1518) | ★ | 222 | 3 / 1 | 单段增长 | [base96200966](verified/catalogue/Seeds11.lean#L1137) |
| [97807088](../results/ordinary_catalog.json#L1531) | ★ | 726 | 3 / 1 | 单段增长 | [base97807088](verified/catalogue/Seeds10.lean#L184) |
| [101403933](../results/ordinary_catalog.json#L1544) | ★ | 526 | 3 / 1 | 单段增长 | [base101403933](verified/catalogue/Seeds11.lean#L1151) |
| [101793777](../results/ordinary_catalog.json#L1557) | ★ | 1,614 | 3 / 1 | 单段增长 | [base101793777](verified/catalogue/Seeds09.lean#L136) |
| [102832724](../results/ordinary_catalog.json#L1570) | ★ | 1,166 | 3 / 1 | 单段增长 | [base102832724](verified/catalogue/Seeds10.lean#L198) |
| [105182274](../results/ordinary_catalog.json#L1583) | ★ | 150 | 3 / 1 | 单段增长 | [base105182274](verified/catalogue/Seeds11.lean#L1165) |
| [106862240](../results/ordinary_catalog.json#L1596) | ★ | 88 | 5 / 1 | 单段增长 | [base106862240](verified/catalogue/Seeds11.lean#L1183) |
| [107812545](../results/ordinary_catalog.json#L1609) | ★ | 984 | 3 / 1 | 单段增长 | [base107812545](verified/catalogue/Seeds10.lean#L212) |
| [108527700](../results/ordinary_catalog.json#L1622) | ★ | 2,074 | 3 / 1 | 单段增长 | [base108527700](verified/catalogue/Seeds08.lean#L80) |
| [112537713](../results/ordinary_catalog.json#L1635) | ★ | 1,130 | 3 / 1 | 单段增长 | [base112537713](verified/catalogue/Seeds10.lean#L226) |
| [116126718](../results/ordinary_catalog.json#L1648) | ★ | 3,470 | 3 / 1 | 单段增长 | [base116126718](verified/catalogue/Seeds07.lean#L54) |
| [119307504](../results/ordinary_catalog.json#L1661) | ★ | 954 | 3 / 1 | 单段增长 | [base119307504](verified/catalogue/Seeds10.lean#L240) |
| [121687238](../results/ordinary_catalog.json#L1674) | ★ | 374 | 3 / 1 | 单段增长 | [base121687238](verified/catalogue/Seeds11.lean#L1197) |
| [122286165](../results/ordinary_catalog.json#L1687) | ★ | 1,604 | 3 / 1 | 单段增长 | [base122286165](verified/catalogue/Seeds09.lean#L150) |
| [127957278](../results/ordinary_catalog.json#L1700) | ★ | 1,072 | 3 / 1 | 单段增长 | [base127957278](verified/catalogue/Seeds10.lean#L254) |
| [137412465](../results/ordinary_catalog.json#L1713) | ★ | 96 | 3 / 1 | 单段增长 | [base137412465](verified/catalogue/Seeds11.lean#L1211) |
| [137488758](../results/ordinary_catalog.json#L1726) | ★ | 2,832 | 3 / 1 | 单段增长 | [base137488758](verified/catalogue/Seeds07.lean#L68) |
| [142098482](../results/ordinary_catalog.json#L1739) | ★ | 338 | 3 / 1 | 单段增长 | [base142098482](verified/catalogue/Seeds11.lean#L1225) |
| [147149696](../results/ordinary_catalog.json#L1752) | ★ | 918 | 3 / 1 | 单段增长 | [base147149696](verified/catalogue/Seeds01.lean#L42) |
| [149063636](../results/ordinary_catalog.json#L1765) | ★ | 1,214 | 3 / 1 | 单段增长 | [base149063636](verified/catalogue/Seeds10.lean#L268) |
| [151756529](../results/ordinary_catalog.json#L1778) | ★ | 636 | 3 / 1 | 单段增长 | [base151756529](verified/catalogue/Seeds10.lean#L282) |
| [152362806](../results/ordinary_catalog.json#L1791) | ★ | 428 | 3 / 1 | 单段增长 | [base152362806](verified/catalogue/Seeds11.lean#L1239) |
| [172826480](../results/ordinary_catalog.json#L1804) | ★ | 570 | 3 / 1 | 单段增长 | [base172826480](verified/catalogue/Seeds11.lean#L1253) |
| [183433412](../results/ordinary_catalog.json#L1817) | ★ | 698 | 3 / 1 | 单段增长 | [base183433412](verified/catalogue/Seeds05.lean#L44) |
| [187354784](../results/ordinary_catalog.json#L1830) | ★ | 224 | 3 / 1 | 单段增长 | [base187354784](verified/catalogue/Seeds11.lean#L1267) |
| [194752118](../results/ordinary_catalog.json#L1843) | ★ | 854 | 3 / 1 | 单段增长 | [base194752118](verified/catalogue/Seeds10.lean#L296) |
| [198609153](../results/ordinary_catalog.json#L1856) | ★ | 316 | 3 / 1 | 单段增长 | [base198609153](verified/catalogue/Seeds11.lean#L1281) |
| [203532869](../results/ordinary_catalog.json#L1869) | ★ | 44 | 3 / 1 | 单段增长 | [base203532869](verified/catalogue/Seeds11.lean#L1295) |
| [204327110](../results/ordinary_catalog.json#L1882) | ★ | 200 | 3 / 1 | 单段增长 | [base204327110](verified/catalogue/Seeds11.lean#L1309) |
| [212128449](../results/ordinary_catalog.json#L1895) | ★ | 1,952 | 3 / 1 | 单段增长 | [base212128449](verified/catalogue/Seeds09.lean#L164) |
| [232967543](../results/ordinary_catalog.json#L1908) | ★ | 826 | 5 / 1 | 单段增长 | [base232967543](verified/catalogue/Seeds09.lean#L182) |
| [250745153](../results/ordinary_catalog.json#L1921) | ★ | 650 | 3 / 1 | 单段增长 | [base250745153](verified/catalogue/Seeds10.lean#L310) |
| [259294722](../results/ordinary_catalog.json#L1934) | ★ | 5,436 | 3 / 1 | 单段增长 | [base259294722](verified/catalogue/Seeds05.lean#L58) |
| [283842546](../results/ordinary_catalog.json#L1947) | ★ | 738 | 3 / 1 | 单段增长 | [base283842546](verified/catalogue/Seeds10.lean#L324) |
| [305775681](../results/ordinary_catalog.json#L1960) | ★ | 636 | 3 / 1 | 单段增长 | [base305775681](verified/catalogue/Seeds10.lean#L338) |
| [309231798](../results/ordinary_catalog.json#L1973) | ★ | 2,140 | 3 / 1 | 单段增长 | [base309231798](verified/catalogue/Seeds08.lean#L94) |
| [309560000](../results/ordinary_catalog.json#L1986) | ★ | 578 | 3 / 1 | 单段增长 | [base309560000](verified/catalogue/Seeds10.lean#L352) |
| [312310517](../results/ordinary_catalog.json#L1999) | ★ | 896 | 3 / 1 | 单段增长 | [base312310517](verified/catalogue/Seeds10.lean#L366) |
| [331013568](../results/ordinary_catalog.json#L2012) | ★ | 1,214 | 5 / 1 | 单段增长 | [base331013568](verified/catalogue/Seeds08.lean#L112) |
| [335098065](../results/ordinary_catalog.json#L2025) | ★ | 898 | 3 / 1 | 单段增长 | [base335098065](verified/catalogue/Seeds10.lean#L380) |
| [338913254](../results/ordinary_catalog.json#L2038) | ★ | 1,242 | 3 / 1 | 单段增长 | [base338913254](verified/catalogue/Seeds10.lean#L394) |
| [347668868](../results/ordinary_catalog.json#L2051) | ★ | 2,104 | 3 / 1 | 单段增长 | [base347668868](verified/catalogue/Seeds08.lean#L126) |
| [349771997](../results/ordinary_catalog.json#L2064) | ★ | 442 | 3 / 1 | 单段增长 | [base349771997](verified/catalogue/Seeds11.lean#L1323) |
| [350089566](../results/ordinary_catalog.json#L2077) | ★ | 1,474 | 3 / 1 | 单段增长 | [base350089566](verified/catalogue/Seeds09.lean#L196) |
| [358967778](../results/ordinary_catalog.json#L2090) | ★ | 510 | 3 / 1 | 单段增长 | [base358967778](verified/catalogue/Seeds11.lean#L1337) |
| [374636018](../results/ordinary_catalog.json#L2103) | ★ | 680 | 3 / 1 | 单段增长 | [base374636018](verified/catalogue/Seeds10.lean#L408) |
| [375604160](../results/ordinary_catalog.json#L2116) | ★ | 1,050 | 3 / 1 | 单段增长 | [base375604160](verified/catalogue/Seeds10.lean#L422) |
| [379730940](../results/ordinary_catalog.json#L2129) | ★ | 2,076 | 3 / 1 | 单段增长 | [base379730940](verified/catalogue/Seeds08.lean#L140) |
| [387621312](../results/ordinary_catalog.json#L2142) | ★ | 5,250 | 3 / 1 | 单段增长 | [base387621312](verified/catalogue/Seeds06.lean#L54) |
| [397299057](../results/ordinary_catalog.json#L2155) | ★ | 3,726 | 3 / 1 | 单段增长 | [base397299057](verified/catalogue/Seeds07.lean#L82) |
| [411125730](../results/ordinary_catalog.json#L2168) | ★ | 258 | 3 / 1 | 单段增长 | [base411125730](verified/catalogue/Seeds11.lean#L1351) |
| [422633037](../results/ordinary_catalog.json#L2181) | ★ | 2,626 | 3 / 1 | 单段增长 | [base422633037](verified/catalogue/Seeds08.lean#L154) |
| [438406279](../results/ordinary_catalog.json#L2194) | ★ | 764 | 5 / 1 | 单段增长 | [base438406279](verified/catalogue/Seeds10.lean#L440) |
| [451315040](../results/ordinary_catalog.json#L2207) | ★ | 1,924 | 3 / 1 | 单段增长 | [base451315040](verified/catalogue/Seeds09.lean#L210) |
| [454327805](../results/ordinary_catalog.json#L2220) | ★ | 530 | 3 / 1 | 单段增长 | [base454327805](verified/catalogue/Seeds06.lean#L68) |
| [455174133](../results/ordinary_catalog.json#L2233) | ★ | 962 | 3 / 1 | 单段增长 | [base455174133](verified/catalogue/Seeds10.lean#L454) |
| [465124416](../results/ordinary_catalog.json#L2246) | ★ | 1,342 | 3 / 1 | 单段增长 | [base465124416](verified/catalogue/Seeds09.lean#L224) |
| [514639553](../results/ordinary_catalog.json#L2259) | ★ | 770 | 3 / 1 | 单段增长 | [base514639553](verified/catalogue/Seeds10.lean#L468) |
| [514668512](../results/ordinary_catalog.json#L2272) | ★ | 128 | 3 / 1 | 单段增长 | [base514668512](verified/catalogue/Seeds11.lean#L1365) |
| [514960944](../results/ordinary_catalog.json#L2285) | ★ | 1,082 | 3 / 1 | 单段增长 | [base514960944](verified/catalogue/Seeds10.lean#L482) |
| [527705282](../results/ordinary_catalog.json#L2298) | ★ | 810 | 5 / 1 | 单段增长 | [base527705282](verified/catalogue/Seeds09.lean#L242) |
| [528985038](../results/ordinary_catalog.json#L2311) | ★ | 174 | 3 / 1 | 单段增长 | [base528985038](verified/catalogue/Seeds11.lean#L1379) |
| [536063186](../results/ordinary_catalog.json#L2324) | ★ | 1,356 | 3 / 1 | 单段增长 | [base536063186](verified/catalogue/Seeds09.lean#L256) |
| [557931102](../results/ordinary_catalog.json#L2337) | ★ | 294 | 3 / 1 | 单段增长 | [base557931102](verified/catalogue/Seeds11.lean#L1393) |
| [559644044](../results/ordinary_catalog.json#L2350) | ★ | 76 | 3 / 1 | 单段增长 | [base559644044](verified/catalogue/Seeds11.lean#L1407) |
| [591475326](../results/ordinary_catalog.json#L2363) | ★ | 2,510 | 3 / 1 | 单段增长 | [base591475326](verified/catalogue/Seeds08.lean#L168) |
| [592279808](../results/ordinary_catalog.json#L2376) | ★ | 124 | 3 / 1 | 单段增长 | [base592279808](verified/catalogue/Seeds11.lean#L1421) |
| [605430624](../results/ordinary_catalog.json#L2389) | ★ | 3,802 | 3 / 1 | 单段增长 | [base605430624](verified/catalogue/Seeds07.lean#L96) |
| [606854417](../results/ordinary_catalog.json#L2402) | ★ | 144 | 3 / 1 | 单段增长 | [base606854417](verified/catalogue/Seeds11.lean#L1435) |
| [608818487](../results/ordinary_catalog.json#L2415) | ★ | 38 | 5 / 1 | 单段增长 | [base608818487](verified/catalogue/Seeds11.lean#L1453) |
| [609562598](../results/ordinary_catalog.json#L2428) | ★ | 2,018 | 3 / 1 | 单段增长 | [base609562598](verified/catalogue/Seeds09.lean#L270) |
| [631031262](../results/ordinary_catalog.json#L2441) | ★ | 1,302 | 3 / 1 | 单段增长 | [base631031262](verified/catalogue/Seeds10.lean#L496) |
| [642589872](../results/ordinary_catalog.json#L2454) | ★ | 582 | 3 / 1 | 单段增长 | [base642589872](verified/catalogue/Seeds10.lean#L510) |
| [657305601](../results/ordinary_catalog.json#L2467) | ★ | 148 | 3 / 1 | 单段增长 | [base657305601](verified/catalogue/Seeds11.lean#L1467) |
| [662778637](../results/ordinary_catalog.json#L2480) | ★ | 1,222 | 5 / 1 | 单段增长 | [base662778637](verified/catalogue/Seeds08.lean#L186) |
| [664305666](../results/ordinary_catalog.json#L2493) | ★ | 162 | 5 / 1 | 单段增长 | [base664305666](verified/catalogue/Seeds11.lean#L1485) |
| [668307522](../results/ordinary_catalog.json#L2506) | ★ | 1,320 | 3 / 1 | 单段增长 | [base668307522](verified/catalogue/Seeds09.lean#L284) |
| [713668929](../results/ordinary_catalog.json#L2519) | ★ | 246 | 3 / 1 | 单段增长 | [base713668929](verified/catalogue/Seeds11.lean#L1499) |
| [714702192](../results/ordinary_catalog.json#L2532) | ★ | 5,224 | 3 / 1 | 单段增长 | [base714702192](verified/catalogue/Seeds06.lean#L82) |
| [716340017](../results/ordinary_catalog.json#L2545) | ★ | 550 | 3 / 1 | 单段增长 | [base716340017](verified/catalogue/Seeds11.lean#L1513) |
| [728536901](../results/ordinary_catalog.json#L2558) | ★ | 1,014 | 3 / 1 | 单段增长 | [base728536901](verified/catalogue/Seeds10.lean#L524) |
| [746524982](../results/ordinary_catalog.json#L2571) | ★ | 1,534 | 5 / 1 | 单段增长 | [base746524982](verified/catalogue/Seeds08.lean#L204) |
| [750044912](../results/ordinary_catalog.json#L2584) | ★ | 1,884 | 3 / 1 | 单段增长 | [base750044912](verified/catalogue/Seeds04.lean#L54) |
| [762069953](../results/ordinary_catalog.json#L2597) | ★ | 1,340 | 3 / 1 | 单段增长 | [base762069953](verified/catalogue/Seeds09.lean#L298) |
| [771164598](../results/ordinary_catalog.json#L2610) | ★ | 340 | 3 / 1 | 单段增长 | [base771164598](verified/catalogue/Seeds11.lean#L1527) |
| [808398326](../results/ordinary_catalog.json#L2623) | ★ | 1,360 | 3 / 1 | 单段增长 | [base808398326](verified/catalogue/Seeds09.lean#L312) |
| [823642961](../results/ordinary_catalog.json#L2636) | ★ | 2,240 | 3 / 1 | 单段增长 | [base823642961](verified/catalogue/Seeds08.lean#L218) |
| [830735858](../results/ordinary_catalog.json#L2649) | ★ | 312 | 3 / 1 | 单段增长 | [base830735858](verified/catalogue/Seeds11.lean#L1541) |
| [856427538](../results/ordinary_catalog.json#L2662) | ★ | 4,052 | 3 / 1 | 单段增长 | [base856427538](verified/catalogue/Seeds05.lean#L72) |
| [919128624](../results/ordinary_catalog.json#L2675) | ★ | 3,638 | 3 / 1 | 单段增长 | [base919128624](verified/catalogue/Seeds07.lean#L110) |
| [921026982](../results/ordinary_catalog.json#L2688) | ★ | 3,028 | 3 / 1 | 单段增长 | [base921026982](verified/catalogue/Seeds07.lean#L124) |
| [995882126](../results/ordinary_catalog.json#L2701) | ★ | 3,340 | 3 / 1 | 单段增长 | [base995882126](verified/catalogue/Seeds07.lean#L138) |
| [5348360272](../results/ordinary_catalog.json#L2714) | ★ | 4,710 | 7 / 1 | 单段增长 | [base5348360272](verified/catalogue/Seeds05.lean#L94) |

## 四步返回构造

以下 13 个进制中，各有一族数位串 $A_k$，对所有 $k\ge1$ 都满足 $T_b^4(A_k)=A_{k+1}$。四个阶段的首尾数字都不相等，因此从每个所列的 $A_1$ 出发都得到一条永远避开回文的轨道。证据包括数位串恒等式、算术核验与明确数位。这些实例单独列出，未计入上述 209 个 Lean 起点定理。

| 进制 | 贡献 | $A_1$ 位数 | 推导 | 数据 |
|---:|---|---:|---|---|
| 50 | 已有 | 80 | [证明](extended-base-shell-families.zh-CN.md) | [证书](../results/extended_base_shell_families.json) |
| 98 | 已有 | 89 | [证明](extended-base-shell-families.zh-CN.md) | [证书](../results/extended_base_shell_families.json) |
| 146 | 已有 + ★ | 166 | [证明](extended-base-shell-families.zh-CN.md) | [证书](../results/extended_base_shell_families.json) |
| 950 | ★ | 1,265 | [证明](discovered-shell-families.zh-CN.md) | [证书](../results/discovered_shell_families.json) |
| 1010 | ★ | 1,478 | [证明](discovered-shell-families.zh-CN.md) | [证书](../results/discovered_shell_families.json) |
| 1106 | ★ | 1,095 | [证明](discovered-shell-families.zh-CN.md) | [证书](../results/discovered_shell_families.json) |
| 1286 | ★ | 2,416 | [证明](base1286-shell-family.zh-CN.md) | [证书](../results/base1286_shell_family.json) |
| 1502 | ★ | 1,852 | [证明](discovered-shell-families.zh-CN.md) | [证书](../results/discovered_shell_families.json) |
| 1538 | ★ | 2,039 | [证明](discovered-shell-families.zh-CN.md) | [证书](../results/discovered_shell_families.json) |
| 1634 | ★ | 433 | [证明](discovered-shell-families.zh-CN.md) | [证书](../results/discovered_shell_families.json) |
| 2906 | ★ | 3,740 | [证明](base2906-smt-family.zh-CN.md) | [证书](../results/base2906_shell_family.json) |
| 27026 | ★ | 9,008 | [证明](parametric-core-layers.zh-CN.md#5-精确外算术与普通-27026-进制-族) | [证书](../results/parametric_discovered_shell_family.json) |
| 4073906 | ★ | 1,583,958 | [证明](base4073906-shell-family.zh-CN.md) | [证书](../results/base4073906_shell_family.json) |

[4073906 进制的完整起点](../results/base4073906_seed_digits.txt.gz)每行存放一个数位。[独立复核说明](base4073906-shell-review.zh-CN.md)介绍了如何复现证书。其余各行可在相应 JSON 文件中查找 `seed_k_1`。单凭中间数位串能返回，还不足以证明完整构造存在。例如 [52866 进制](terminal-core-centers.zh-CN.md#6-从一个返回的核心到一个普通的利克瑞尔家族)就不满足必要的外围方程。

## 前人工作

| 进制 | 来源及与本表的关系 |
|---|---|
| 2 的幂 | [p196.org 收录的早期材料](https://p196.org/html/papers3.html)和 [22 的二进制证明](https://oeis.org/A058042/a058042.txt)。四进制参见[是否检查起点的区别](positive-steps.zh-CN.md)。 |
| 4、11、17、26 | [David Seal 在 1996 年的例子](https://www.mathpages.com/home/dseal.htm)。[复核程序](reference-proofs.zh-CN.md)重现这四例。17 和 26 进制直接采用原例。 |
| 6 | [Tyler B. Hughes 的六条轨道](https://mathdiscoveries.org/results/lychrel-base-6-families)和[其他周期 12 的构造](https://github.com/dew-web/lychrel-self-similar/blob/main/docs/PRIORITY.md)。[逐项对比](base6-orbits.zh-CN.md#4-与已知族系的关系)说明了哪些编码会与这六条轨道相遇。 |
| 9、13 | [九进制构造](https://github.com/dew-web/lychrel-self-similar/blob/main/base9/RESULT.md)与[十三进制的中心重复段](https://doi.org/10.5281/zenodo.25183741)。 |
| 50、98、146 | [mizopl 的早期构造](https://doi.org/10.5281/zenodo.23468033)及[相关实例](https://github.com/dew-web/lychrel-self-similar/blob/main/docs/PRIORITY.md)。 |

本表汇总 LychrelF 所提供的证据。[其他项目](https://github.com/dew-web/lychrel-self-similar#readme)还报告了 **20、77、235、306、390、467** 进制的例子。这些外部结果不计入上面的两张表。
