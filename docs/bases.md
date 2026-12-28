# Lychrel numbers by base

**English** · [简体中文](bases.zh-CN.md)

[Project](../README.md) · [Results](results.md) · [Proof replay](verified/README.md)

The tables cover **846 distinct bases**, including **147 odd bases**.
Lean and Nanoda checked at least one explicit seed in each base.
The [two odd bases with disjoint pairs](#disjoint-eight-step-pairs),
[nine bases with repeated exterior schedules](#repeated-exterior-schedules),
[172 additions through a million bases](#four-steps-through-a-million-bases),
[122 more four-step bases](#four-step-extension),
[121 new four-step bases](#four-step-survey),
[eight six- and eight-step bases](#six-and-eight-steps),
[126 other paired bases](#base-five-and-other-paired-returns),
[62 other bases](#additional-kernel-checked-seeds),
[209 archived entries](#kernel-checked-seeds) and
[13 four-step constructions](#four-step-constructions) are disjoint.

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
  separate trajectories from the six earlier ones. In [base 9](nine-word.md) the number of disjoint trajectories grows
  at least exponentially with the input length. In [base 13](base13-one-run.md)
  four branches classify the shortest one-run returns. In
  [base 146](base146-context-shell-families.md) an asymmetric construction
  gives a family with two parameters. These extensions have their own proofs.
  The table gives one representative per base.

## Disjoint eight-step pairs

In each of these [two odd bases](eight-examples.md), two equal-length starts give trajectories that never meet. The table lists the first of each pair. [Both kernels](../results/eight_examples_lean.json) checked all four starts.

| Base | Credit | Digits | Steps / growth | Line | Lean |
|---:|---|---:|---:|---:|---|
| [1045](../results/eight_examples.json#L9) | ★ | 2,646 | 8 / 2 | [1](../results/eight_examples.txt#L1) | `base1045` |
| [2889](../results/eight_examples.json#L55) | ★ | 859 | 8 / 2 | [3](../results/eight_examples.txt#L3) | `base2889` |

## Repeated exterior schedules

These [three examples](center-powers.md) also give the shortest returns in their bases. The [two-kernel report](../results/center_powers_lean.json) checks the explicit integers. The last column gives the Lean theorem name.

| Base | Credit | Digits | Steps / growth | Line | Lean |
|---:|---|---:|---:|---:|---|
| [1446](../results/center_powers.json#L9) | ★ | 464 | 10 / 2 | [1](../results/center_powers.txt#L1) | `base1446` |
| [1794](../results/center_powers.json#L34) | ★ | 4,012 | 8 / 4 | [2](../results/center_powers.txt#L2) | `base1794` |
| [3702](../results/center_powers.json#L57) | ★ | 5,552 | 8 / 4 | [3](../results/center_powers.txt#L3) | `base3702` |
| [5954](../results/deep_centers.json#L9) | ★ | 6,158 | 8 / 4 | [1](../results/deep_centers.txt#L1) | `base5954` |
| [8762](../results/broad_centers.json#L9) | ★ | 268,848 | 8 / 4 | 1 | `base8762` |
| [17666](../results/center_branches.json#L32) | ★ | 33,078 | 8 / 4 | [2](../results/center_branches.txt#L2) | `base17666` |
| [22242](../results/broad_centers.json#L32) | ★ | 87,664 | 8 / 4 | 2 | `base22242` |
| [29754](../results/broad_centers.json#L55) | ★ | 129,318 | 8 / 4 | 3 | `base29754` |
| [42626](../results/broad_centers.json#L78) | ★ | 28,180 | 8 / 4 | 4 | `base42626` |
| [63870](../results/broad_centers.json#L101) | ★ | 114,802 | 8 / 4 | 5 | `base63870` |
| [90866](../results/broad_centers.json#L124) | ★ | 71,686 | 8 / 4 | 6 | `base90866` |

For the [six new bases](broad-centers.md), line numbers refer to the decompressed [digit file](../results/broad_centers.txt.xz). [Both kernels](../results/broad_centers_lean.json) checked each starting value.

The [new centers](center-branches.md) give two disjoint trajectories in base 17666 and, together with the earlier center, four in base 5954. [Both kernels](../results/center_branches_lean.json) checked the two new starts.

In [base 5954](deep-centers.md), the [two-kernel check](../results/deep_centers_lean.json) covers the 6,158-digit start of an eight-step return. [Two 6,155-digit starts](../results/deep_starts.txt) enter the family after five and nine additions. The [disjointness theorem](../results/deep_starts_lean.json) separates their trajectories for all time.

## Four steps through a million bases

The [third interval](four-million.md) gives 176 explicit examples. Bases 671311, 673264, 732086 and 893071 are already listed below. The other 172 appear here. To decode a line of the [residuals](../results/four_million.txt.xz), run `python3 -B -I scripts/four_survey.py --million --base 603201` with the desired base. Each proof link identifies the [replayed module](../results/four_million_lean.json) for that integer.

| Base | Credit | Digits | Steps / growth | Line | Lean |
|---:|---|---:|---:|---:|---|
| [500826](../results/four_million.json#L10) | ★ | 78,682 | 4 / 2 | 1 | [Million001](../results/four_million_lean.json#L15) |
| [506326](../results/four_million.json#L29) | ★ | 39,598 | 4 / 2 | 2 | [Million001](../results/four_million_lean.json#L15) |
| [506930](../results/four_million.json#L48) | ★ | 405,966 | 4 / 2 | 3 | [Million002](../results/four_million_lean.json#L42) |
| [511746](../results/four_million.json#L67) | ★ | 755,422 | 4 / 2 | 4 | [Million003](../results/four_million_lean.json#L67) |
| [514482](../results/four_million.json#L86) | ★ | 387,192 | 4 / 2 | 5 | [Million004](../results/four_million_lean.json#L92) |
| [516076](../results/four_million.json#L105) | ★ | 190,030 | 4 / 2 | 6 | [Million005](../results/four_million_lean.json#L117) |
| [518034](../results/four_million.json#L124) | ★ | 17,984 | 4 / 2 | 7 | [Million005](../results/four_million_lean.json#L117) |
| [524826](../results/four_million.json#L143) | ★ | 20,934 | 4 / 2 | 8 | [Million005](../results/four_million_lean.json#L117) |
| [526434](../results/four_million.json#L162) | ★ | 458,962 | 4 / 2 | 9 | [Million006](../results/four_million_lean.json#L144) |
| [531890](../results/four_million.json#L181) | ★ | 16,102 | 4 / 2 | 10 | [Million007](../results/four_million_lean.json#L169) |
| [533576](../results/four_million.json#L200) | ★ | 103,344 | 4 / 2 | 11 | [Million007](../results/four_million_lean.json#L169) |
| [535934](../results/four_million.json#L219) | ★ | 588,086 | 4 / 2 | 12 | [Million008](../results/four_million_lean.json#L195) |
| [540770](../results/four_million.json#L238) | ★ | 812,038 | 4 / 2 | 13 | [Million009](../results/four_million_lean.json#L220) |
| [542258](../results/four_million.json#L257) | ★ | 184,902 | 4 / 2 | 14 | [Million010](../results/four_million_lean.json#L245) |
| [547166](../results/four_million.json#L276) | ★ | 697,140 | 4 / 2 | 15 | [Million011](../results/four_million_lean.json#L270) |
| [548994](../results/four_million.json#L295) | ★ | 430,084 | 4 / 2 | 16 | [Million012](../results/four_million_lean.json#L295) |
| [549818](../results/four_million.json#L314) | ★ | 72,970 | 4 / 2 | 17 | [Million013](../results/four_million_lean.json#L320) |
| [550866](../results/four_million.json#L333) | ★ | 1,017,224 | 4 / 2 | 18 | [Million014](../results/four_million_lean.json#L345) |
| [552350](../results/four_million.json#L352) | ★ | 705,606 | 4 / 2 | 19 | [Million015](../results/four_million_lean.json#L370) |
| [557426](../results/four_million.json#L371) | ★ | 809,604 | 4 / 2 | 20 | [Million016](../results/four_million_lean.json#L395) |
| [560076](../results/four_million.json#L390) | ★ | 26,188 | 4 / 2 | 21 | [Million017](../results/four_million_lean.json#L420) |
| [560766](../results/four_million.json#L409) | ★ | 115,550 | 4 / 2 | 22 | [Million017](../results/four_million_lean.json#L420) |
| [567554](../results/four_million.json#L428) | ★ | 98,492 | 4 / 2 | 23 | [Million017](../results/four_million_lean.json#L420) |
| [568566](../results/four_million.json#L447) | ★ | 18,980 | 4 / 2 | 24 | [Million017](../results/four_million_lean.json#L420) |
| [569154](../results/four_million.json#L466) | ★ | 201,906 | 4 / 2 | 25 | [Million018](../results/four_million_lean.json#L448) |
| [571706](../results/four_million.json#L485) | ★ | 231,638 | 4 / 2 | 26 | [Million019](../results/four_million_lean.json#L473) |
| [575970](../results/four_million.json#L504) | ★ | 587,054 | 4 / 2 | 27 | [Million020](../results/four_million_lean.json#L498) |
| [580826](../results/four_million.json#L523) | ★ | 33,356 | 4 / 2 | 28 | [Million021](../results/four_million_lean.json#L523) |
| [583314](../results/four_million.json#L542) | ★ | 707,890 | 4 / 2 | 29 | [Million022](../results/four_million_lean.json#L548) |
| [588530](../results/four_million.json#L561) | ★ | 1,178,864 | 4 / 2 | 30 | [Million023](../results/four_million_lean.json#L573) |
| [592446](../results/four_million.json#L580) | ★ | 971,340 | 4 / 2 | 31 | [Million024](../results/four_million_lean.json#L598) |
| [597326](../results/four_million.json#L599) | ★ | 217,742 | 4 / 2 | 32 | [Million025](../results/four_million_lean.json#L623) |
| [603201](../results/four_million.json#L618) | ★ | 5,218 | 4 / 2 | 33 | [Million025](../results/four_million_lean.json#L623) |
| [604022](../results/four_million.json#L637) | ★ | 1,060,892 | 4 / 2 | 34 | [Million026](../results/four_million_lean.json#L649) |
| [616826](../results/four_million.json#L656) | ★ | 377,364 | 4 / 2 | 35 | [Million027](../results/four_million_lean.json#L674) |
| [618306](../results/four_million.json#L675) | ★ | 51,160 | 4 / 2 | 36 | [Million028](../results/four_million_lean.json#L699) |
| [619106](../results/four_million.json#L694) | ★ | 386,700 | 4 / 2 | 37 | [Million029](../results/four_million_lean.json#L724) |
| [621326](../results/four_million.json#L713) | ★ | 33,556 | 4 / 2 | 38 | [Million030](../results/four_million_lean.json#L749) |
| [622706](../results/four_million.json#L732) | ★ | 34,280 | 4 / 2 | 39 | [Million030](../results/four_million_lean.json#L749) |
| [626898](../results/four_million.json#L751) | ★ | 731,362 | 4 / 2 | 40 | [Million031](../results/four_million_lean.json#L775) |
| [628406](../results/four_million.json#L770) | ★ | 65,714 | 4 / 2 | 41 | [Million032](../results/four_million_lean.json#L800) |
| [631298](../results/four_million.json#L789) | ★ | 454,886 | 4 / 2 | 42 | [Million033](../results/four_million_lean.json#L825) |
| [636534](../results/four_million.json#L808) | ★ | 728,354 | 4 / 2 | 43 | [Million034](../results/four_million_lean.json#L850) |
| [639326](../results/four_million.json#L827) | ★ | 37,798 | 4 / 2 | 44 | [Million035](../results/four_million_lean.json#L875) |
| [639890](../results/four_million.json#L846) | ★ | 98,512 | 4 / 2 | 45 | [Million035](../results/four_million_lean.json#L875) |
| [641826](../results/four_million.json#L865) | ★ | 12,604 | 4 / 2 | 46 | [Million035](../results/four_million_lean.json#L875) |
| [643586](../results/four_million.json#L884) | ★ | 830,814 | 4 / 2 | 47 | [Million036](../results/four_million_lean.json#L902) |
| [645326](../results/four_million.json#L903) | ★ | 368,706 | 4 / 2 | 48 | [Million037](../results/four_million_lean.json#L927) |
| [648076](../results/four_million.json#L922) | ★ | 264,224 | 4 / 2 | 49 | [Million038](../results/four_million_lean.json#L952) |
| [652178](../results/four_million.json#L941) | ★ | 736,636 | 4 / 2 | 50 | [Million039](../results/four_million_lean.json#L977) |
| [652826](../results/four_million.json#L960) | ★ | 120,268 | 4 / 2 | 51 | [Million040](../results/four_million_lean.json#L1002) |
| [655286](../results/four_million.json#L979) | ★ | 1,136,130 | 4 / 2 | 52 | [Million041](../results/four_million_lean.json#L1027) |
| [655326](../results/four_million.json#L998) | ★ | 125,970 | 4 / 2 | 53 | [Million042](../results/four_million_lean.json#L1052) |
| [661346](../results/four_million.json#L1017) | ★ | 1,078,066 | 4 / 2 | 54 | [Million043](../results/four_million_lean.json#L1077) |
| [667650](../results/four_million.json#L1036) | ★ | 22,120 | 4 / 2 | 55 | [Million044](../results/four_million_lean.json#L1102) |
| [668076](../results/four_million.json#L1055) | ★ | 399,886 | 4 / 2 | 56 | [Million045](../results/four_million_lean.json#L1127) |
| [668130](../results/four_million.json#L1074) | ★ | 129,996 | 4 / 2 | 57 | [Million046](../results/four_million_lean.json#L1152) |
| [670610](../results/four_million.json#L1093) | ★ | 497,616 | 4 / 2 | 58 | [Million047](../results/four_million_lean.json#L1177) |
| [675170](../results/four_million.json#L1150) | ★ | 775,122 | 4 / 2 | 61 | [Million049](../results/four_million_lean.json#L1228) |
| [675326](../results/four_million.json#L1169) | ★ | 41,844 | 4 / 2 | 62 | [Million050](../results/four_million_lean.json#L1253) |
| [680762](../results/four_million.json#L1188) | ★ | 617,730 | 4 / 2 | 63 | [Million051](../results/four_million_lean.json#L1278) |
| [687666](../results/four_million.json#L1207) | ★ | 44,964 | 4 / 2 | 64 | [Million052](../results/four_million_lean.json#L1303) |
| [688826](../results/four_million.json#L1226) | ★ | 30,780 | 4 / 2 | 65 | [Million052](../results/four_million_lean.json#L1303) |
| [689666](../results/four_million.json#L1245) | ★ | 886,460 | 4 / 2 | 66 | [Million053](../results/four_million_lean.json#L1329) |
| [691958](../results/four_million.json#L1264) | ★ | 567,594 | 4 / 2 | 67 | [Million054](../results/four_million_lean.json#L1354) |
| [698738](../results/four_million.json#L1283) | ★ | 24,580 | 4 / 2 | 68 | [Million055](../results/four_million_lean.json#L1379) |
| [705351](../results/four_million.json#L1302) | ★ | 166,734 | 4 / 2 | 69 | [Million055](../results/four_million_lean.json#L1379) |
| [705883](../results/four_million.json#L1321) | ★ | 26,382 | 4 / 2 | 70 | [Million055](../results/four_million_lean.json#L1379) |
| [708818](../results/four_million.json#L1340) | ★ | 92,304 | 4 / 2 | 71 | [Million055](../results/four_million_lean.json#L1379) |
| [712076](../results/four_million.json#L1359) | ★ | 5,642 | 4 / 2 | 72 | [Million055](../results/four_million_lean.json#L1379) |
| [719762](../results/four_million.json#L1378) | ★ | 1,138,526 | 4 / 2 | 73 | [Million056](../results/four_million_lean.json#L1408) |
| [724146](../results/four_million.json#L1397) | ★ | 307,502 | 4 / 2 | 74 | [Million057](../results/four_million_lean.json#L1433) |
| [729626](../results/four_million.json#L1416) | ★ | 1,282,224 | 4 / 2 | 75 | [Million058](../results/four_million_lean.json#L1458) |
| [730076](../results/four_million.json#L1435) | ★ | 109,078 | 4 / 2 | 76 | [Million059](../results/four_million_lean.json#L1483) |
| [733922](../results/four_million.json#L1473) | ★ | 553,846 | 4 / 2 | 78 | [Million060](../results/four_million_lean.json#L1509) |
| [734306](../results/four_million.json#L1492) | ★ | 1,225,536 | 4 / 2 | 79 | [Million061](../results/four_million_lean.json#L1534) |
| [735326](../results/four_million.json#L1511) | ★ | 215,298 | 4 / 2 | 80 | [Million062](../results/four_million_lean.json#L1559) |
| [738826](../results/four_million.json#L1530) | ★ | 32,266 | 4 / 2 | 81 | [Million062](../results/four_million_lean.json#L1559) |
| [741906](../results/four_million.json#L1549) | ★ | 1,082,048 | 4 / 2 | 82 | [Million063](../results/four_million_lean.json#L1585) |
| [743390](../results/four_million.json#L1568) | ★ | 711,662 | 4 / 2 | 83 | [Million064](../results/four_million_lean.json#L1610) |
| [744201](../results/four_million.json#L1587) | ★ | 18,812 | 4 / 2 | 84 | [Million065](../results/four_million_lean.json#L1635) |
| [745182](../results/four_million.json#L1606) | ★ | 1,024,800 | 4 / 2 | 85 | [Million066](../results/four_million_lean.json#L1660) |
| [745458](../results/four_million.json#L1625) | ★ | 427,188 | 4 / 2 | 86 | [Million067](../results/four_million_lean.json#L1685) |
| [745826](../results/four_million.json#L1644) | ★ | 424,320 | 4 / 2 | 87 | [Million068](../results/four_million_lean.json#L1710) |
| [747650](../results/four_million.json#L1663) | ★ | 625,090 | 4 / 2 | 88 | [Million069](../results/four_million_lean.json#L1735) |
| [748826](../results/four_million.json#L1682) | ★ | 14,020 | 4 / 2 | 89 | [Million070](../results/four_million_lean.json#L1760) |
| [750450](../results/four_million.json#L1701) | ★ | 934,538 | 4 / 2 | 90 | [Million071](../results/four_million_lean.json#L1785) |
| [760076](../results/four_million.json#L1720) | ★ | 356,808 | 4 / 2 | 91 | [Million072](../results/four_million_lean.json#L1810) |
| [767326](../results/four_million.json#L1739) | ★ | 6,622 | 4 / 2 | 92 | [Million073](../results/four_million_lean.json#L1835) |
| [767930](../results/four_million.json#L1758) | ★ | 468,454 | 4 / 2 | 93 | [Million074](../results/four_million_lean.json#L1860) |
| [768414](../results/four_million.json#L1777) | ★ | 669,964 | 4 / 2 | 94 | [Million075](../results/four_million_lean.json#L1885) |
| [769286](../results/four_million.json#L1796) | ★ | 310,634 | 4 / 2 | 95 | [Million076](../results/four_million_lean.json#L1910) |
| [770018](../results/four_million.json#L1815) | ★ | 107,336 | 4 / 2 | 96 | [Million077](../results/four_million_lean.json#L1935) |
| [781146](../results/four_million.json#L1834) | ★ | 442,264 | 4 / 2 | 97 | [Million078](../results/four_million_lean.json#L1960) |
| [783746](../results/four_million.json#L1853) | ★ | 1,566,502 | 4 / 2 | 98 | [Million079](../results/four_million_lean.json#L1985) |
| [785498](../results/four_million.json#L1872) | ★ | 707,380 | 4 / 2 | 99 | [Million080](../results/four_million_lean.json#L2010) |
| [786962](../results/four_million.json#L1891) | ★ | 211,118 | 4 / 2 | 100 | [Million081](../results/four_million_lean.json#L2035) |
| [788066](../results/four_million.json#L1910) | ★ | 738,266 | 4 / 2 | 101 | [Million082](../results/four_million_lean.json#L2060) |
| [792122](../results/four_million.json#L1929) | ★ | 499,976 | 4 / 2 | 102 | [Million083](../results/four_million_lean.json#L2085) |
| [793326](../results/four_million.json#L1948) | ★ | 11,646 | 4 / 2 | 103 | [Million084](../results/four_million_lean.json#L2110) |
| [793826](../results/four_million.json#L1967) | ★ | 17,482 | 4 / 2 | 104 | [Million084](../results/four_million_lean.json#L2110) |
| [796826](../results/four_million.json#L1986) | ★ | 692,656 | 4 / 2 | 105 | [Million085](../results/four_million_lean.json#L2136) |
| [797490](../results/four_million.json#L2005) | ★ | 1,178,748 | 4 / 2 | 106 | [Million086](../results/four_million_lean.json#L2161) |
| [802801](../results/four_million.json#L2024) | ★ | 45,896 | 4 / 2 | 107 | [Million087](../results/four_million_lean.json#L2186) |
| [803201](../results/four_million.json#L2043) | ★ | 9,702 | 4 / 2 | 108 | [Million087](../results/four_million_lean.json#L2186) |
| [804076](../results/four_million.json#L2062) | ★ | 65,630 | 4 / 2 | 109 | [Million087](../results/four_million_lean.json#L2186) |
| [805010](../results/four_million.json#L2081) | ★ | 1,456,406 | 4 / 2 | 110 | [Million088](../results/four_million_lean.json#L2213) |
| [808426](../results/four_million.json#L2100) | ★ | 43,996 | 4 / 2 | 111 | [Million089](../results/four_million_lean.json#L2238) |
| [811201](../results/four_million.json#L2119) | ★ | 190,750 | 4 / 2 | 112 | [Million089](../results/four_million_lean.json#L2238) |
| [815106](../results/four_million.json#L2138) | ★ | 613,386 | 4 / 2 | 113 | [Million090](../results/four_million_lean.json#L2264) |
| [815154](../results/four_million.json#L2157) | ★ | 1,074,264 | 4 / 2 | 114 | [Million091](../results/four_million_lean.json#L2289) |
| [816306](../results/four_million.json#L2176) | ★ | 1,542,414 | 4 / 2 | 115 | [Million092](../results/four_million_lean.json#L2314) |
| [817410](../results/four_million.json#L2195) | ★ | 681,844 | 4 / 2 | 116 | [Million093](../results/four_million_lean.json#L2339) |
| [818826](../results/four_million.json#L2214) | ★ | 25,582 | 4 / 2 | 117 | [Million094](../results/four_million_lean.json#L2364) |
| [822876](../results/four_million.json#L2233) | ★ | 179,604 | 4 / 2 | 118 | [Million094](../results/four_million_lean.json#L2364) |
| [823646](../results/four_million.json#L2252) | ★ | 1,613,904 | 4 / 2 | 119 | [Million095](../results/four_million_lean.json#L2390) |
| [825326](../results/four_million.json#L2271) | ★ | 1,381,080 | 4 / 2 | 120 | [Million096](../results/four_million_lean.json#L2415) |
| [825530](../results/four_million.json#L2290) | ★ | 76,932 | 4 / 2 | 121 | [Million097](../results/four_million_lean.json#L2440) |
| [827282](../results/four_million.json#L2309) | ★ | 661,346 | 4 / 2 | 122 | [Million098](../results/four_million_lean.json#L2465) |
| [833970](../results/four_million.json#L2328) | ★ | 1,469,230 | 4 / 2 | 123 | [Million099](../results/four_million_lean.json#L2490) |
| [841842](../results/four_million.json#L2347) | ★ | 653,854 | 4 / 2 | 124 | [Million100](../results/four_million_lean.json#L2515) |
| [844826](../results/four_million.json#L2366) | ★ | 219,530 | 4 / 2 | 125 | [Million101](../results/four_million_lean.json#L2540) |
| [846686](../results/four_million.json#L2385) | ★ | 1,311,980 | 4 / 2 | 126 | [Million102](../results/four_million_lean.json#L2565) |
| [848958](../results/four_million.json#L2404) | ★ | 58,256 | 4 / 2 | 127 | [Million103](../results/four_million_lean.json#L2590) |
| [849201](../results/four_million.json#L2423) | ★ | 315,780 | 4 / 2 | 128 | [Million104](../results/four_million_lean.json#L2615) |
| [852830](../results/four_million.json#L2442) | ★ | 725,716 | 4 / 2 | 129 | [Million105](../results/four_million_lean.json#L2640) |
| [857810](../results/four_million.json#L2461) | ★ | 220,522 | 4 / 2 | 130 | [Million106](../results/four_million_lean.json#L2665) |
| [858076](../results/four_million.json#L2480) | ★ | 161,274 | 4 / 2 | 131 | [Million107](../results/four_million_lean.json#L2690) |
| [858974](../results/four_million.json#L2499) | ★ | 1,171,246 | 4 / 2 | 132 | [Million108](../results/four_million_lean.json#L2715) |
| [860126](../results/four_million.json#L2518) | ★ | 234,250 | 4 / 2 | 133 | [Million109](../results/four_million_lean.json#L2740) |
| [862076](../results/four_million.json#L2537) | ★ | 959,152 | 4 / 2 | 134 | [Million110](../results/four_million_lean.json#L2765) |
| [866054](../results/four_million.json#L2556) | ★ | 20,684 | 4 / 2 | 135 | [Million111](../results/four_million_lean.json#L2790) |
| [869298](../results/four_million.json#L2575) | ★ | 619,232 | 4 / 2 | 136 | [Million112](../results/four_million_lean.json#L2815) |
| [873650](../results/four_million.json#L2594) | ★ | 1,339,016 | 4 / 2 | 137 | [Million113](../results/four_million_lean.json#L2840) |
| [874826](../results/four_million.json#L2613) | ★ | 24,600 | 4 / 2 | 138 | [Million114](../results/four_million_lean.json#L2865) |
| [876139](../results/four_million.json#L2632) | ★ | 99,618 | 4 / 2 | 139 | [Million114](../results/four_million_lean.json#L2865) |
| [883958](../results/four_million.json#L2651) | ★ | 786,724 | 4 / 2 | 140 | [Million115](../results/four_million_lean.json#L2891) |
| [887186](../results/four_million.json#L2670) | ★ | 247,350 | 4 / 2 | 141 | [Million116](../results/four_million_lean.json#L2916) |
| [892082](../results/four_million.json#L2689) | ★ | 1,108,546 | 4 / 2 | 142 | [Million117](../results/four_million_lean.json#L2941) |
| [894076](../results/four_million.json#L2727) | ★ | 17,056 | 4 / 2 | 144 | [Million118](../results/four_million_lean.json#L2966) |
| [896076](../results/four_million.json#L2746) | ★ | 130,300 | 4 / 2 | 145 | [Million118](../results/four_million_lean.json#L2966) |
| [902978](../results/four_million.json#L2765) | ★ | 1,390,762 | 4 / 2 | 146 | [Million119](../results/four_million_lean.json#L2993) |
| [904766](../results/four_million.json#L2784) | ★ | 1,770,168 | 4 / 2 | 147 | [Million120](../results/four_million_lean.json#L3018) |
| [904826](../results/four_million.json#L2803) | ★ | 935,696 | 4 / 2 | 148 | [Million121](../results/four_million_lean.json#L3043) |
| [908606](../results/four_million.json#L2822) | ★ | 1,806,540 | 4 / 2 | 149 | [Million122](../results/four_million_lean.json#L3068) |
| [908826](../results/four_million.json#L2841) | ★ | 56,074 | 4 / 2 | 150 | [Million123](../results/four_million_lean.json#L3093) |
| [908882](../results/four_million.json#L2860) | ★ | 1,729,152 | 4 / 2 | 151 | [Million124](../results/four_million_lean.json#L3118) |
| [912326](../results/four_million.json#L2879) | ★ | 17,674 | 4 / 2 | 152 | [Million125](../results/four_million_lean.json#L3143) |
| [916446](../results/four_million.json#L2898) | ★ | 1,793,274 | 4 / 2 | 153 | [Million126](../results/four_million_lean.json#L3168) |
| [916742](../results/four_million.json#L2917) | ★ | 361,386 | 4 / 2 | 154 | [Million127](../results/four_million_lean.json#L3193) |
| [923294](../results/four_million.json#L2936) | ★ | 441,650 | 4 / 2 | 155 | [Million128](../results/four_million_lean.json#L3218) |
| [925922](../results/four_million.json#L2955) | ★ | 371,964 | 4 / 2 | 156 | [Million129](../results/four_million_lean.json#L3243) |
| [927330](../results/four_million.json#L2974) | ★ | 1,582,892 | 4 / 2 | 157 | [Million130](../results/four_million_lean.json#L3268) |
| [932076](../results/four_million.json#L2993) | ★ | 107,900 | 4 / 2 | 158 | [Million131](../results/four_million_lean.json#L3293) |
| [938486](../results/four_million.json#L3012) | ★ | 1,275,672 | 4 / 2 | 159 | [Million132](../results/four_million_lean.json#L3318) |
| [949182](../results/four_million.json#L3031) | ★ | 37,224 | 4 / 2 | 160 | [Million133](../results/four_million_lean.json#L3343) |
| [955806](../results/four_million.json#L3050) | ★ | 1,642,404 | 4 / 2 | 161 | [Million134](../results/four_million_lean.json#L3368) |
| [960739](../results/four_million.json#L3069) | ★ | 150,348 | 4 / 2 | 162 | [Million135](../results/four_million_lean.json#L3393) |
| [962270](../results/four_million.json#L3088) | ★ | 695,210 | 4 / 2 | 163 | [Million136](../results/four_million_lean.json#L3418) |
| [965090](../results/four_million.json#L3107) | ★ | 69,060 | 4 / 2 | 164 | [Million137](../results/four_million_lean.json#L3443) |
| [965466](../results/four_million.json#L3126) | ★ | 1,283,426 | 4 / 2 | 165 | [Million138](../results/four_million_lean.json#L3468) |
| [966326](../results/four_million.json#L3145) | ★ | 67,646 | 4 / 2 | 166 | [Million139](../results/four_million_lean.json#L3493) |
| [968076](../results/four_million.json#L3164) | ★ | 319,086 | 4 / 2 | 167 | [Million140](../results/four_million_lean.json#L3518) |
| [970082](../results/four_million.json#L3183) | ★ | 16,472 | 4 / 2 | 168 | [Million140](../results/four_million_lean.json#L3518) |
| [972126](../results/four_million.json#L3202) | ★ | 807,374 | 4 / 2 | 169 | [Million141](../results/four_million_lean.json#L3544) |
| [974718](../results/four_million.json#L3221) | ★ | 1,391,076 | 4 / 2 | 170 | [Million142](../results/four_million_lean.json#L3569) |
| [981650](../results/four_million.json#L3240) | ★ | 715,446 | 4 / 2 | 171 | [Million143](../results/four_million_lean.json#L3594) |
| [988826](../results/four_million.json#L3259) | ★ | 109,552 | 4 / 2 | 172 | [Million144](../results/four_million_lean.json#L3619) |
| [991218](../results/four_million.json#L3278) | ★ | 340,156 | 4 / 2 | 173 | [Million145](../results/four_million_lean.json#L3644) |
| [991326](../results/four_million.json#L3297) | ★ | 14,658 | 4 / 2 | 174 | [Million146](../results/four_million_lean.json#L3669) |
| [995326](../results/four_million.json#L3316) | ★ | 32,390 | 4 / 2 | 175 | [Million146](../results/four_million_lean.json#L3669) |
| [998426](../results/four_million.json#L3335) | ★ | 9,688 | 4 / 2 | 176 | [Million146](../results/four_million_lean.json#L3669) |

## Four-step extension

The [second interval](four-extension.md) contains 130 examples. The seven one-digit returns and base 406898 already appear below. The other 122 are listed here. Use `python3 -B -I scripts/four_survey.py --extension --base 254603` with the desired base to decode a line of the [residuals](../results/four_extension.txt.xz). The last column links to the [kernel checks](../results/four_extension_lean.json).

| Base | Credit | Digits | Steps / growth | Line | Lean |
|---:|---|---:|---:|---:|---|
| [250826](../results/four_extension.json#L10) | ★ | 16,740 | 4 / 2 | 1 | [Extension001](../results/four_extension_lean.json#L15) |
| [254603](../results/four_extension.json#L29) | ★ | 30,234 | 4 / 2 | 2 | [Extension001](../results/four_extension_lean.json#L15) |
| [254826](../results/four_extension.json#L48) | ★ | 310,014 | 4 / 2 | 3 | [Extension002](../results/four_extension_lean.json#L42) |
| [258826](../results/four_extension.json#L86) | ★ | 4,534 | 4 / 2 | 5 | [Extension002](../results/four_extension_lean.json#L42) |
| [261326](../results/four_extension.json#L105) | ★ | 185,230 | 4 / 2 | 6 | [Extension003](../results/four_extension_lean.json#L69) |
| [262010](../results/four_extension.json#L124) | ★ | 11,412 | 4 / 2 | 7 | [Extension003](../results/four_extension_lean.json#L69) |
| [262658](../results/four_extension.json#L143) | ★ | 306,432 | 4 / 2 | 8 | [Extension004](../results/four_extension_lean.json#L95) |
| [264076](../results/four_extension.json#L162) | ★ | 7,506 | 4 / 2 | 9 | [Extension004](../results/four_extension_lean.json#L95) |
| [264626](../results/four_extension.json#L181) | ★ | 154,940 | 4 / 2 | 10 | [Extension005](../results/four_extension_lean.json#L121) |
| [265106](../results/four_extension.json#L200) | ★ | 383,636 | 4 / 2 | 11 | [Extension006](../results/four_extension_lean.json#L146) |
| [265142](../results/four_extension.json#L219) | ★ | 176,752 | 4 / 2 | 12 | [Extension007](../results/four_extension_lean.json#L171) |
| [266498](../results/four_extension.json#L238) | ★ | 492,968 | 4 / 2 | 13 | [Extension008](../results/four_extension_lean.json#L196) |
| [271230](../results/four_extension.json#L276) | ★ | 384,044 | 4 / 2 | 15 | [Extension010](../results/four_extension_lean.json#L246) |
| [272326](../results/four_extension.json#L295) | ★ | 30,208 | 4 / 2 | 16 | [Extension011](../results/four_extension_lean.json#L271) |
| [279410](../results/four_extension.json#L314) | ★ | 294,926 | 4 / 2 | 17 | [Extension011](../results/four_extension_lean.json#L271) |
| [281826](../results/four_extension.json#L333) | ★ | 1,420 | 4 / 2 | 18 | [Extension011](../results/four_extension_lean.json#L271) |
| [281858](../results/four_extension.json#L352) | ★ | 142,642 | 4 / 2 | 19 | [Extension012](../results/four_extension_lean.json#L298) |
| [282076](../results/four_extension.json#L371) | ★ | 18,810 | 4 / 2 | 20 | [Extension012](../results/four_extension_lean.json#L298) |
| [282750](../results/four_extension.json#L390) | ★ | 13,958 | 4 / 2 | 21 | [Extension012](../results/four_extension_lean.json#L298) |
| [283826](../results/four_extension.json#L409) | ★ | 374,498 | 4 / 2 | 22 | [Extension013](../results/four_extension_lean.json#L325) |
| [285906](../results/four_extension.json#L428) | ★ | 22,272 | 4 / 2 | 23 | [Extension014](../results/four_extension_lean.json#L350) |
| [286430](../results/four_extension.json#L447) | ★ | 514,338 | 4 / 2 | 24 | [Extension015](../results/four_extension_lean.json#L375) |
| [287954](../results/four_extension.json#L466) | ★ | 127,682 | 4 / 2 | 25 | [Extension016](../results/four_extension_lean.json#L400) |
| [288006](../results/four_extension.json#L485) | ★ | 16,018 | 4 / 2 | 26 | [Extension016](../results/four_extension_lean.json#L400) |
| [288198](../results/four_extension.json#L504) | ★ | 81,106 | 4 / 2 | 27 | [Extension016](../results/four_extension_lean.json#L400) |
| [292242](../results/four_extension.json#L523) | ★ | 191,946 | 4 / 2 | 28 | [Extension017](../results/four_extension_lean.json#L427) |
| [292514](../results/four_extension.json#L542) | ★ | 27,678 | 4 / 2 | 29 | [Extension017](../results/four_extension_lean.json#L427) |
| [293250](../results/four_extension.json#L561) | ★ | 394,744 | 4 / 2 | 30 | [Extension018](../results/four_extension_lean.json#L453) |
| [293586](../results/four_extension.json#L580) | ★ | 374,360 | 4 / 2 | 31 | [Extension019](../results/four_extension_lean.json#L478) |
| [294330](../results/four_extension.json#L599) | ★ | 194,532 | 4 / 2 | 32 | [Extension020](../results/four_extension_lean.json#L503) |
| [296946](../results/four_extension.json#L618) | ★ | 353,300 | 4 / 2 | 33 | [Extension021](../results/four_extension_lean.json#L528) |
| [300726](../results/four_extension.json#L637) | ★ | 177,192 | 4 / 2 | 34 | [Extension022](../results/four_extension_lean.json#L553) |
| [303326](../results/four_extension.json#L656) | ★ | 69,540 | 4 / 2 | 35 | [Extension022](../results/four_extension_lean.json#L553) |
| [303474](../results/four_extension.json#L675) | ★ | 97,134 | 4 / 2 | 36 | [Extension022](../results/four_extension_lean.json#L553) |
| [306182](../results/four_extension.json#L694) | ★ | 253,776 | 4 / 2 | 37 | [Extension023](../results/four_extension_lean.json#L580) |
| [307410](../results/four_extension.json#L713) | ★ | 99,828 | 4 / 2 | 38 | [Extension024](../results/four_extension_lean.json#L605) |
| [308282](../results/four_extension.json#L732) | ★ | 33,094 | 4 / 2 | 39 | [Extension024](../results/four_extension_lean.json#L605) |
| [309110](../results/four_extension.json#L751) | ★ | 609,404 | 4 / 2 | 40 | [Extension025](../results/four_extension_lean.json#L631) |
| [310050](../results/four_extension.json#L770) | ★ | 203,194 | 4 / 2 | 41 | [Extension026](../results/four_extension_lean.json#L656) |
| [311947](../results/four_extension.json#L789) | ★ | 112,842 | 4 / 2 | 42 | [Extension026](../results/four_extension_lean.json#L656) |
| [312158](../results/four_extension.json#L808) | ★ | 110,422 | 4 / 2 | 43 | [Extension027](../results/four_extension_lean.json#L682) |
| [313826](../results/four_extension.json#L827) | ★ | 517,022 | 4 / 2 | 44 | [Extension028](../results/four_extension_lean.json#L707) |
| [315986](../results/four_extension.json#L846) | ★ | 408,218 | 4 / 2 | 45 | [Extension029](../results/four_extension_lean.json#L732) |
| [317586](../results/four_extension.json#L865) | ★ | 139,886 | 4 / 2 | 46 | [Extension030](../results/four_extension_lean.json#L757) |
| [317826](../results/four_extension.json#L884) | ★ | 22,762 | 4 / 2 | 47 | [Extension030](../results/four_extension_lean.json#L757) |
| [320076](../results/four_extension.json#L903) | ★ | 44,742 | 4 / 2 | 48 | [Extension030](../results/four_extension_lean.json#L757) |
| [320318](../results/four_extension.json#L922) | ★ | 188,658 | 4 / 2 | 49 | [Extension031](../results/four_extension_lean.json#L784) |
| [322826](../results/four_extension.json#L941) | ★ | 63,496 | 4 / 2 | 50 | [Extension031](../results/four_extension_lean.json#L784) |
| [323202](../results/four_extension.json#L960) | ★ | 211,112 | 4 / 2 | 51 | [Extension032](../results/four_extension_lean.json#L810) |
| [324076](../results/four_extension.json#L979) | ★ | 6,180 | 4 / 2 | 52 | [Extension032](../results/four_extension_lean.json#L810) |
| [326274](../results/four_extension.json#L998) | ★ | 104,180 | 4 / 2 | 53 | [Extension032](../results/four_extension_lean.json#L810) |
| [328076](../results/four_extension.json#L1017) | ★ | 27,208 | 4 / 2 | 54 | [Extension032](../results/four_extension_lean.json#L810) |
| [328562](../results/four_extension.json#L1036) | ★ | 198,318 | 4 / 2 | 55 | [Extension033](../results/four_extension_lean.json#L838) |
| [328826](../results/four_extension.json#L1055) | ★ | 49,984 | 4 / 2 | 56 | [Extension033](../results/four_extension_lean.json#L838) |
| [333314](../results/four_extension.json#L1074) | ★ | 191,546 | 4 / 2 | 57 | [Extension034](../results/four_extension_lean.json#L864) |
| [334170](../results/four_extension.json#L1093) | ★ | 445,064 | 4 / 2 | 58 | [Extension035](../results/four_extension_lean.json#L889) |
| [337526](../results/four_extension.json#L1112) | ★ | 35,270 | 4 / 2 | 59 | [Extension036](../results/four_extension_lean.json#L914) |
| [340826](../results/four_extension.json#L1131) | ★ | 6,394 | 4 / 2 | 60 | [Extension036](../results/four_extension_lean.json#L914) |
| [344978](../results/four_extension.json#L1150) | ★ | 278,380 | 4 / 2 | 61 | [Extension036](../results/four_extension_lean.json#L914) |
| [346076](../results/four_extension.json#L1169) | ★ | 14,342 | 4 / 2 | 62 | [Extension036](../results/four_extension_lean.json#L914) |
| [346578](../results/four_extension.json#L1188) | ★ | 16,834 | 4 / 2 | 63 | [Extension037](../results/four_extension_lean.json#L942) |
| [351326](../results/four_extension.json#L1207) | ★ | 64,818 | 4 / 2 | 64 | [Extension037](../results/four_extension_lean.json#L942) |
| [353219](../results/four_extension.json#L1226) | ★ | 53,284 | 4 / 2 | 65 | [Extension037](../results/four_extension_lean.json#L942) |
| [353326](../results/four_extension.json#L1245) | ★ | 10,154 | 4 / 2 | 66 | [Extension037](../results/four_extension_lean.json#L942) |
| [356222](../results/four_extension.json#L1264) | ★ | 432,186 | 4 / 2 | 67 | [Extension038](../results/four_extension_lean.json#L970) |
| [356466](../results/four_extension.json#L1283) | ★ | 117,896 | 4 / 2 | 68 | [Extension039](../results/four_extension_lean.json#L995) |
| [357506](../results/four_extension.json#L1302) | ★ | 185,480 | 4 / 2 | 69 | [Extension039](../results/four_extension_lean.json#L995) |
| [359346](../results/four_extension.json#L1321) | ★ | 522,892 | 4 / 2 | 70 | [Extension040](../results/four_extension_lean.json#L1021) |
| [360076](../results/four_extension.json#L1340) | ★ | 13,510 | 4 / 2 | 71 | [Extension041](../results/four_extension_lean.json#L1046) |
| [360826](../results/four_extension.json#L1359) | ★ | 1,110 | 4 / 2 | 72 | [Extension041](../results/four_extension_lean.json#L1046) |
| [360926](../results/four_extension.json#L1378) | ★ | 372,198 | 4 / 2 | 73 | [Extension042](../results/four_extension_lean.json#L1072) |
| [365426](../results/four_extension.json#L1397) | ★ | 475,402 | 4 / 2 | 74 | [Extension043](../results/four_extension_lean.json#L1097) |
| [373746](../results/four_extension.json#L1416) | ★ | 2,954 | 4 / 2 | 75 | [Extension044](../results/four_extension_lean.json#L1122) |
| [373958](../results/four_extension.json#L1435) | ★ | 46,998 | 4 / 2 | 76 | [Extension044](../results/four_extension_lean.json#L1122) |
| [377826](../results/four_extension.json#L1454) | ★ | 11,076 | 4 / 2 | 77 | [Extension044](../results/four_extension_lean.json#L1122) |
| [380222](../results/four_extension.json#L1473) | ★ | 217,036 | 4 / 2 | 78 | [Extension044](../results/four_extension_lean.json#L1122) |
| [386076](../results/four_extension.json#L1511) | ★ | 137,516 | 4 / 2 | 80 | [Extension045](../results/four_extension_lean.json#L1151) |
| [386226](../results/four_extension.json#L1530) | ★ | 373,012 | 4 / 2 | 81 | [Extension046](../results/four_extension_lean.json#L1176) |
| [387170](../results/four_extension.json#L1549) | ★ | 149,228 | 4 / 2 | 82 | [Extension047](../results/four_extension_lean.json#L1201) |
| [387326](../results/four_extension.json#L1568) | ★ | 53,762 | 4 / 2 | 83 | [Extension047](../results/four_extension_lean.json#L1201) |
| [388226](../results/four_extension.json#L1587) | ★ | 269,522 | 4 / 2 | 84 | [Extension048](../results/four_extension_lean.json#L1227) |
| [391518](../results/four_extension.json#L1606) | ★ | 70,016 | 4 / 2 | 85 | [Extension048](../results/four_extension_lean.json#L1227) |
| [392882](../results/four_extension.json#L1625) | ★ | 455,740 | 4 / 2 | 86 | [Extension049](../results/four_extension_lean.json#L1253) |
| [397826](../results/four_extension.json#L1644) | ★ | 701,198 | 4 / 2 | 87 | [Extension050](../results/four_extension_lean.json#L1278) |
| [401626](../results/four_extension.json#L1663) | ★ | 8,244 | 4 / 2 | 88 | [Extension051](../results/four_extension_lean.json#L1303) |
| [402826](../results/four_extension.json#L1682) | ★ | 27,852 | 4 / 2 | 89 | [Extension051](../results/four_extension_lean.json#L1303) |
| [412638](../results/four_extension.json#L1739) | ★ | 750,592 | 4 / 2 | 92 | [Extension053](../results/four_extension_lean.json#L1355) |
| [412934](../results/four_extension.json#L1758) | ★ | 533,108 | 4 / 2 | 93 | [Extension054](../results/four_extension_lean.json#L1380) |
| [413330](../results/four_extension.json#L1777) | ★ | 659,674 | 4 / 2 | 94 | [Extension055](../results/four_extension_lean.json#L1405) |
| [414326](../results/four_extension.json#L1796) | ★ | 29,372 | 4 / 2 | 95 | [Extension056](../results/four_extension_lean.json#L1430) |
| [416886](../results/four_extension.json#L1815) | ★ | 788,944 | 4 / 2 | 96 | [Extension057](../results/four_extension_lean.json#L1455) |
| [416978](../results/four_extension.json#L1834) | ★ | 275,628 | 4 / 2 | 97 | [Extension058](../results/four_extension_lean.json#L1480) |
| [421938](../results/four_extension.json#L1853) | ★ | 282,108 | 4 / 2 | 98 | [Extension059](../results/four_extension_lean.json#L1505) |
| [423987](../results/four_extension.json#L1891) | ★ | 88,534 | 4 / 2 | 100 | [Extension060](../results/four_extension_lean.json#L1531) |
| [430466](../results/four_extension.json#L1910) | ★ | 368,092 | 4 / 2 | 101 | [Extension061](../results/four_extension_lean.json#L1556) |
| [435654](../results/four_extension.json#L1929) | ★ | 183,814 | 4 / 2 | 102 | [Extension062](../results/four_extension_lean.json#L1581) |
| [436826](../results/four_extension.json#L1948) | ★ | 5,212 | 4 / 2 | 103 | [Extension062](../results/four_extension_lean.json#L1581) |
| [438866](../results/four_extension.json#L1967) | ★ | 6,414 | 4 / 2 | 104 | [Extension062](../results/four_extension_lean.json#L1581) |
| [441826](../results/four_extension.json#L1986) | ★ | 26,012 | 4 / 2 | 105 | [Extension062](../results/four_extension_lean.json#L1581) |
| [446546](../results/four_extension.json#L2005) | ★ | 548,064 | 4 / 2 | 106 | [Extension063](../results/four_extension_lean.json#L1609) |
| [448076](../results/four_extension.json#L2024) | ★ | 6,848 | 4 / 2 | 107 | [Extension064](../results/four_extension_lean.json#L1634) |
| [455138](../results/four_extension.json#L2043) | ★ | 329,748 | 4 / 2 | 108 | [Extension064](../results/four_extension_lean.json#L1634) |
| [457826](../results/four_extension.json#L2062) | ★ | 9,988 | 4 / 2 | 109 | [Extension064](../results/four_extension_lean.json#L1634) |
| [461574](../results/four_extension.json#L2081) | ★ | 657,712 | 4 / 2 | 110 | [Extension065](../results/four_extension_lean.json#L1661) |
| [472694](../results/four_extension.json#L2100) | ★ | 119,322 | 4 / 2 | 111 | [Extension066](../results/four_extension_lean.json#L1686) |
| [476306](../results/four_extension.json#L2138) | ★ | 790,656 | 4 / 2 | 113 | [Extension067](../results/four_extension_lean.json#L1712) |
| [477326](../results/four_extension.json#L2157) | ★ | 35,968 | 4 / 2 | 114 | [Extension068](../results/four_extension_lean.json#L1737) |
| [477570](../results/four_extension.json#L2176) | ★ | 258,744 | 4 / 2 | 115 | [Extension068](../results/four_extension_lean.json#L1737) |
| [478326](../results/four_extension.json#L2195) | ★ | 15,468 | 4 / 2 | 116 | [Extension068](../results/four_extension_lean.json#L1737) |
| [478386](../results/four_extension.json#L2214) | ★ | 570,310 | 4 / 2 | 117 | [Extension069](../results/four_extension_lean.json#L1764) |
| [480498](../results/four_extension.json#L2252) | ★ | 796,226 | 4 / 2 | 119 | [Extension071](../results/four_extension_lean.json#L1814) |
| [482658](../results/four_extension.json#L2271) | ★ | 209,104 | 4 / 2 | 120 | [Extension072](../results/four_extension_lean.json#L1839) |
| [484076](../results/four_extension.json#L2290) | ★ | 84,482 | 4 / 2 | 121 | [Extension072](../results/four_extension_lean.json#L1839) |
| [488658](../results/four_extension.json#L2309) | ★ | 539,204 | 4 / 2 | 122 | [Extension073](../results/four_extension_lean.json#L1865) |
| [489278](../results/four_extension.json#L2328) | ★ | 312,236 | 4 / 2 | 123 | [Extension074](../results/four_extension_lean.json#L1890) |
| [489326](../results/four_extension.json#L2347) | ★ | 5,930 | 4 / 2 | 124 | [Extension074](../results/four_extension_lean.json#L1890) |
| [490826](../results/four_extension.json#L2366) | ★ | 112,884 | 4 / 2 | 125 | [Extension075](../results/four_extension_lean.json#L1916) |
| [492402](../results/four_extension.json#L2385) | ★ | 236,072 | 4 / 2 | 126 | [Extension075](../results/four_extension_lean.json#L1916) |
| [492890](../results/four_extension.json#L2404) | ★ | 120,356 | 4 / 2 | 127 | [Extension076](../results/four_extension_lean.json#L1942) |
| [493326](../results/four_extension.json#L2423) | ★ | 268,972 | 4 / 2 | 128 | [Extension077](../results/four_extension_lean.json#L1967) |
| [493826](../results/four_extension.json#L2442) | ★ | 7,918 | 4 / 2 | 129 | [Extension077](../results/four_extension_lean.json#L1967) |
| [497201](../results/four_extension.json#L2461) | ★ | 28,892 | 4 / 2 | 130 | [Extension077](../results/four_extension_lean.json#L1967) |

## Four-step survey

The [survey](four-survey.md) covers 124 positive cases between 100,002 and
250,001 and three examples beyond the interval. Six bases already have
entries below (106642, 135826, 149383, 216676, 217423, 219826). The other
121 appear here. The line numbers refer to the decompressed [residuals](../results/four_residues.txt.xz).
Use `python3 -B -I scripts/four_survey.py --base 100082` with the desired base
to recover the original digits. The [packed proofs](packed-digits.md)
check the explicit integer for each base.

| Base | Credit | Digits | Steps / growth | Line | Lean |
|---:|---|---:|---:|---:|---|
| [100082](../results/four_survey.json#L10) | ★ | 149,106 | 4 / 2 | 1 | [Four001](../results/four_survey_lean.json#L15) |
| [101326](../results/four_survey.json#L29) | ★ | 8,222 | 4 / 2 | 2 | [Four001](../results/four_survey_lean.json#L15) |
| [101906](../results/four_survey.json#L48) | ★ | 11,566 | 4 / 2 | 3 | [Four001](../results/four_survey_lean.json#L15) |
| [102206](../results/four_survey.json#L67) | ★ | 177,748 | 4 / 2 | 4 | [Four001](../results/four_survey_lean.json#L15) |
| [103650](../results/four_survey.json#L86) | ★ | 106,070 | 4 / 2 | 5 | [Four002](../results/four_survey_lean.json#L44) |
| [103682](../results/four_survey.json#L105) | ★ | 156,708 | 4 / 2 | 6 | [Four002](../results/four_survey_lean.json#L44) |
| [104076](../results/four_survey.json#L124) | ★ | 53,324 | 4 / 2 | 7 | [Four002](../results/four_survey_lean.json#L44) |
| [104450](../results/four_survey.json#L143) | ★ | 126,990 | 4 / 2 | 8 | [Four003](../results/four_survey_lean.json#L71) |
| [104826](../results/four_survey.json#L162) | ★ | 2,768 | 4 / 2 | 9 | [Four003](../results/four_survey_lean.json#L71) |
| [105906](../results/four_survey.json#L181) | ★ | 189,566 | 4 / 2 | 10 | [Four003](../results/four_survey_lean.json#L71) |
| [106076](../results/four_survey.json#L200) | ★ | 5,934 | 4 / 2 | 11 | [Four003](../results/four_survey_lean.json#L71) |
| [106826](../results/four_survey.json#L238) | ★ | 147,258 | 4 / 2 | 13 | [Four004](../results/four_survey_lean.json#L100) |
| [107958](../results/four_survey.json#L257) | ★ | 191,338 | 4 / 2 | 14 | [Four004](../results/four_survey_lean.json#L100) |
| [108510](../results/four_survey.json#L276) | ★ | 210,794 | 4 / 2 | 15 | [Four005](../results/four_survey_lean.json#L126) |
| [109803](../results/four_survey.json#L295) | ★ | 67,556 | 4 / 2 | 16 | [Four005](../results/four_survey_lean.json#L126) |
| [110210](../results/four_survey.json#L314) | ★ | 155,532 | 4 / 2 | 17 | [Four006](../results/four_survey_lean.json#L152) |
| [110326](../results/four_survey.json#L333) | ★ | 1,742 | 4 / 2 | 18 | [Four006](../results/four_survey_lean.json#L152) |
| [111618](../results/four_survey.json#L352) | ★ | 215,880 | 4 / 2 | 19 | [Four007](../results/four_survey_lean.json#L178) |
| [114746](../results/four_survey.json#L371) | ★ | 207,464 | 4 / 2 | 20 | [Four008](../results/four_survey_lean.json#L203) |
| [115586](../results/four_survey.json#L390) | ★ | 183,908 | 4 / 2 | 21 | [Four009](../results/four_survey_lean.json#L228) |
| [117854](../results/four_survey.json#L409) | ★ | 133,572 | 4 / 2 | 22 | [Four009](../results/four_survey_lean.json#L228) |
| [117986](../results/four_survey.json#L428) | ★ | 16,148 | 4 / 2 | 23 | [Four009](../results/four_survey_lean.json#L228) |
| [123746](../results/four_survey.json#L447) | ★ | 139,724 | 4 / 2 | 24 | [Four010](../results/four_survey_lean.json#L255) |
| [124338](../results/four_survey.json#L466) | ★ | 54,694 | 4 / 2 | 25 | [Four010](../results/four_survey_lean.json#L255) |
| [124406](../results/four_survey.json#L485) | ★ | 7,928 | 4 / 2 | 26 | [Four010](../results/four_survey_lean.json#L255) |
| [124674](../results/four_survey.json#L504) | ★ | 199,030 | 4 / 2 | 27 | [Four011](../results/four_survey_lean.json#L282) |
| [126078](../results/four_survey.json#L523) | ★ | 126,586 | 4 / 2 | 28 | [Four011](../results/four_survey_lean.json#L282) |
| [129506](../results/four_survey.json#L542) | ★ | 169,118 | 4 / 2 | 29 | [Four012](../results/four_survey_lean.json#L308) |
| [130434](../results/four_survey.json#L561) | ★ | 138,880 | 4 / 2 | 30 | [Four012](../results/four_survey_lean.json#L308) |
| [130826](../results/four_survey.json#L580) | ★ | 65,368 | 4 / 2 | 31 | [Four013](../results/four_survey_lean.json#L334) |
| [131326](../results/four_survey.json#L599) | ★ | 1,990 | 4 / 2 | 32 | [Four013](../results/four_survey_lean.json#L334) |
| [133346](../results/four_survey.json#L618) | ★ | 48,388 | 4 / 2 | 33 | [Four013](../results/four_survey_lean.json#L334) |
| [133466](../results/four_survey.json#L637) | ★ | 256,456 | 4 / 2 | 34 | [Four014](../results/four_survey_lean.json#L361) |
| [133950](../results/four_survey.json#L656) | ★ | 224,814 | 4 / 2 | 35 | [Four015](../results/four_survey_lean.json#L386) |
| [134642](../results/four_survey.json#L675) | ★ | 11,204 | 4 / 2 | 36 | [Four015](../results/four_survey_lean.json#L386) |
| [134802](../results/four_survey.json#L694) | ★ | 232,938 | 4 / 2 | 37 | [Four016](../results/four_survey_lean.json#L412) |
| [135326](../results/four_survey.json#L713) | ★ | 70,398 | 4 / 2 | 38 | [Four016](../results/four_survey_lean.json#L412) |
| [135570](../results/four_survey.json#L732) | ★ | 241,538 | 4 / 2 | 39 | [Four017](../results/four_survey_lean.json#L438) |
| [136076](../results/four_survey.json#L770) | ★ | 64,830 | 4 / 2 | 41 | [Four017](../results/four_survey_lean.json#L438) |
| [138870](../results/four_survey.json#L789) | ★ | 20,452 | 4 / 2 | 42 | [Four017](../results/four_survey_lean.json#L438) |
| [140882](../results/four_survey.json#L808) | ★ | 23,550 | 4 / 2 | 43 | [Four018](../results/four_survey_lean.json#L466) |
| [144001](../results/four_survey.json#L827) | ★ | 8,234 | 4 / 2 | 44 | [Four018](../results/four_survey_lean.json#L466) |
| [144076](../results/four_survey.json#L846) | ★ | 19,748 | 4 / 2 | 45 | [Four018](../results/four_survey_lean.json#L466) |
| [144242](../results/four_survey.json#L865) | ★ | 239,024 | 4 / 2 | 46 | [Four018](../results/four_survey_lean.json#L466) |
| [144770](../results/four_survey.json#L884) | ★ | 50,624 | 4 / 2 | 47 | [Four018](../results/four_survey_lean.json#L466) |
| [145076](../results/four_survey.json#L903) | ★ | 229,510 | 4 / 2 | 48 | [Four019](../results/four_survey_lean.json#L495) |
| [145506](../results/four_survey.json#L922) | ★ | 201,996 | 4 / 2 | 49 | [Four020](../results/four_survey_lean.json#L520) |
| [145586](../results/four_survey.json#L941) | ★ | 20,066 | 4 / 2 | 50 | [Four020](../results/four_survey_lean.json#L520) |
| [145842](../results/four_survey.json#L960) | ★ | 142,164 | 4 / 2 | 51 | [Four021](../results/four_survey_lean.json#L546) |
| [146234](../results/four_survey.json#L979) | ★ | 38,502 | 4 / 2 | 52 | [Four021](../results/four_survey_lean.json#L546) |
| [146490](../results/four_survey.json#L998) | ★ | 1,560 | 4 / 2 | 53 | [Four021](../results/four_survey_lean.json#L546) |
| [148406](../results/four_survey.json#L1017) | ★ | 126,100 | 4 / 2 | 54 | [Four021](../results/four_survey_lean.json#L546) |
| [148826](../results/four_survey.json#L1036) | ★ | 26,722 | 4 / 2 | 55 | [Four021](../results/four_survey_lean.json#L546) |
| [149346](../results/four_survey.json#L1055) | ★ | 2,350 | 4 / 2 | 56 | [Four021](../results/four_survey_lean.json#L546) |
| [150330](../results/four_survey.json#L1093) | ★ | 296,936 | 4 / 2 | 58 | [Four022](../results/four_survey_lean.json#L577) |
| [151358](../results/four_survey.json#L1112) | ★ | 22,310 | 4 / 2 | 59 | [Four022](../results/four_survey_lean.json#L577) |
| [153206](../results/four_survey.json#L1131) | ★ | 79,818 | 4 / 2 | 60 | [Four023](../results/four_survey_lean.json#L603) |
| [153826](../results/four_survey.json#L1150) | ★ | 11,076 | 4 / 2 | 61 | [Four023](../results/four_survey_lean.json#L603) |
| [157326](../results/four_survey.json#L1169) | ★ | 5,208 | 4 / 2 | 62 | [Four023](../results/four_survey_lean.json#L603) |
| [157406](../results/four_survey.json#L1188) | ★ | 52,180 | 4 / 2 | 63 | [Four023](../results/four_survey_lean.json#L603) |
| [157650](../results/four_survey.json#L1207) | ★ | 132,560 | 4 / 2 | 64 | [Four023](../results/four_survey_lean.json#L603) |
| [159026](../results/four_survey.json#L1226) | ★ | 200,858 | 4 / 2 | 65 | [Four024](../results/four_survey_lean.json#L632) |
| [160076](../results/four_survey.json#L1245) | ★ | 29,694 | 4 / 2 | 66 | [Four024](../results/four_survey_lean.json#L632) |
| [164076](../results/four_survey.json#L1264) | ★ | 10,850 | 4 / 2 | 67 | [Four024](../results/four_survey_lean.json#L632) |
| [167390](../results/four_survey.json#L1283) | ★ | 153,366 | 4 / 2 | 68 | [Four025](../results/four_survey_lean.json#L659) |
| [167426](../results/four_survey.json#L1302) | ★ | 236,398 | 4 / 2 | 69 | [Four026](../results/four_survey_lean.json#L684) |
| [169010](../results/four_survey.json#L1321) | ★ | 252,462 | 4 / 2 | 70 | [Four027](../results/four_survey_lean.json#L709) |
| [171446](../results/four_survey.json#L1340) | ★ | 146,932 | 4 / 2 | 71 | [Four028](../results/four_survey_lean.json#L734) |
| [172826](../results/four_survey.json#L1359) | ★ | 96,506 | 4 / 2 | 72 | [Four028](../results/four_survey_lean.json#L734) |
| [172898](../results/four_survey.json#L1378) | ★ | 212,900 | 4 / 2 | 73 | [Four029](../results/four_survey_lean.json#L760) |
| [173534](../results/four_survey.json#L1397) | ★ | 147,124 | 4 / 2 | 74 | [Four030](../results/four_survey_lean.json#L785) |
| [173826](../results/four_survey.json#L1416) | ★ | 1,616 | 4 / 2 | 75 | [Four030](../results/four_survey_lean.json#L785) |
| [177662](../results/four_survey.json#L1435) | ★ | 71,368 | 4 / 2 | 76 | [Four030](../results/four_survey_lean.json#L785) |
| [178610](../results/four_survey.json#L1454) | ★ | 225,254 | 4 / 2 | 77 | [Four031](../results/four_survey_lean.json#L812) |
| [181110](../results/four_survey.json#L1473) | ★ | 329,724 | 4 / 2 | 78 | [Four032](../results/four_survey_lean.json#L837) |
| [182251](../results/four_survey.json#L1492) | ★ | 1,856 | 4 / 2 | 79 | [Four032](../results/four_survey_lean.json#L837) |
| [184034](../results/four_survey.json#L1511) | ★ | 45,908 | 4 / 2 | 80 | [Four033](../results/four_survey_lean.json#L863) |
| [184050](../results/four_survey.json#L1530) | ★ | 369,012 | 4 / 2 | 81 | [Four034](../results/four_survey_lean.json#L888) |
| [184178](../results/four_survey.json#L1549) | ★ | 96,056 | 4 / 2 | 82 | [Four035](../results/four_survey_lean.json#L913) |
| [184826](../results/four_survey.json#L1568) | ★ | 93,468 | 4 / 2 | 83 | [Four035](../results/four_survey_lean.json#L913) |
| [185326](../results/four_survey.json#L1587) | ★ | 4,792 | 4 / 2 | 84 | [Four035](../results/four_survey_lean.json#L913) |
| [185690](../results/four_survey.json#L1606) | ★ | 298,574 | 4 / 2 | 85 | [Four036](../results/four_survey_lean.json#L940) |
| [186038](../results/four_survey.json#L1625) | ★ | 227,716 | 4 / 2 | 86 | [Four037](../results/four_survey_lean.json#L965) |
| [190076](../results/four_survey.json#L1644) | ★ | 305,686 | 4 / 2 | 87 | [Four038](../results/four_survey_lean.json#L990) |
| [190326](../results/four_survey.json#L1663) | ★ | 25,516 | 4 / 2 | 88 | [Four038](../results/four_survey_lean.json#L990) |
| [190706](../results/four_survey.json#L1682) | ★ | 34,032 | 4 / 2 | 89 | [Four039](../results/four_survey_lean.json#L1016) |
| [191326](../results/four_survey.json#L1701) | ★ | 5,350 | 4 / 2 | 90 | [Four039](../results/four_survey_lean.json#L1016) |
| [191666](../results/four_survey.json#L1720) | ★ | 24,332 | 4 / 2 | 91 | [Four039](../results/four_survey_lean.json#L1016) |
| [192076](../results/four_survey.json#L1739) | ★ | 5,454 | 4 / 2 | 92 | [Four039](../results/four_survey_lean.json#L1016) |
| [194076](../results/four_survey.json#L1758) | ★ | 60,872 | 4 / 2 | 93 | [Four039](../results/four_survey_lean.json#L1016) |
| [194326](../results/four_survey.json#L1777) | ★ | 32,222 | 4 / 2 | 94 | [Four039](../results/four_survey_lean.json#L1016) |
| [201278](../results/four_survey.json#L1796) | ★ | 32,394 | 4 / 2 | 95 | [Four039](../results/four_survey_lean.json#L1016) |
| [202826](../results/four_survey.json#L1815) | ★ | 11,402 | 4 / 2 | 96 | [Four039](../results/four_survey_lean.json#L1016) |
| [204826](../results/four_survey.json#L1834) | ★ | 11,940 | 4 / 2 | 97 | [Four039](../results/four_survey_lean.json#L1016) |
| [205362](../results/four_survey.json#L1853) | ★ | 48,300 | 4 / 2 | 98 | [Four039](../results/four_survey_lean.json#L1016) |
| [209330](../results/four_survey.json#L1872) | ★ | 378,268 | 4 / 2 | 99 | [Four040](../results/four_survey_lean.json#L1050) |
| [213714](../results/four_survey.json#L1891) | ★ | 139,806 | 4 / 2 | 100 | [Four041](../results/four_survey_lean.json#L1075) |
| [214274](../results/four_survey.json#L1910) | ★ | 234,326 | 4 / 2 | 101 | [Four042](../results/four_survey_lean.json#L1100) |
| [220506](../results/four_survey.json#L1986) | ★ | 228,460 | 4 / 2 | 105 | [Four043](../results/four_survey_lean.json#L1128) |
| [221018](../results/four_survey.json#L2005) | ★ | 173,452 | 4 / 2 | 106 | [Four044](../results/four_survey_lean.json#L1153) |
| [222398](../results/four_survey.json#L2024) | ★ | 171,690 | 4 / 2 | 107 | [Four044](../results/four_survey_lean.json#L1153) |
| [223326](../results/four_survey.json#L2043) | ★ | 16,094 | 4 / 2 | 108 | [Four045](../results/four_survey_lean.json#L1179) |
| [225003](../results/four_survey.json#L2062) | ★ | 55,536 | 4 / 2 | 109 | [Four045](../results/four_survey_lean.json#L1179) |
| [227326](../results/four_survey.json#L2081) | ★ | 9,366 | 4 / 2 | 110 | [Four045](../results/four_survey_lean.json#L1179) |
| [228410](../results/four_survey.json#L2100) | ★ | 265,508 | 4 / 2 | 111 | [Four045](../results/four_survey_lean.json#L1179) |
| [228530](../results/four_survey.json#L2119) | ★ | 198,218 | 4 / 2 | 112 | [Four046](../results/four_survey_lean.json#L1207) |
| [229501](../results/four_survey.json#L2138) | ★ | 2,690 | 4 / 2 | 113 | [Four046](../results/four_survey_lean.json#L1207) |
| [229554](../results/four_survey.json#L2157) | ★ | 223,576 | 4 / 2 | 114 | [Four047](../results/four_survey_lean.json#L1233) |
| [232427](../results/four_survey.json#L2176) | ★ | 9,752 | 4 / 2 | 115 | [Four047](../results/four_survey_lean.json#L1233) |
| [233282](../results/four_survey.json#L2195) | ★ | 370,646 | 4 / 2 | 116 | [Four048](../results/four_survey_lean.json#L1259) |
| [234326](../results/four_survey.json#L2214) | ★ | 37,058 | 4 / 2 | 117 | [Four049](../results/four_survey_lean.json#L1284) |
| [235190](../results/four_survey.json#L2233) | ★ | 105,598 | 4 / 2 | 118 | [Four049](../results/four_survey_lean.json#L1284) |
| [236826](../results/four_survey.json#L2252) | ★ | 8,180 | 4 / 2 | 119 | [Four049](../results/four_survey_lean.json#L1284) |
| [241586](../results/four_survey.json#L2271) | ★ | 349,182 | 4 / 2 | 120 | [Four050](../results/four_survey_lean.json#L1311) |
| [243201](../results/four_survey.json#L2290) | ★ | 26,000 | 4 / 2 | 121 | [Four051](../results/four_survey_lean.json#L1336) |
| [245306](../results/four_survey.json#L2309) | ★ | 93,660 | 4 / 2 | 122 | [Four051](../results/four_survey_lean.json#L1336) |
| [245426](../results/four_survey.json#L2328) | ★ | 473,056 | 4 / 2 | 123 | [Four052](../results/four_survey_lean.json#L1362) |
| [248958](../results/four_survey.json#L2347) | ★ | 56,874 | 4 / 2 | 124 | [Four053](../results/four_survey_lean.json#L1387) |
| [406898](../results/four_survey.json#L2366) | ★ | 448,404 | 4 / 2 | 125 | [Four054](../results/four_survey_lean.json#L1412) |
| [732086](../results/four_survey.json#L2385) | ★ | 213,626 | 4 / 2 | 126 | [Four055](../results/four_survey_lean.json#L1437) |
| [1828994](../results/four_survey.json#L2404) | ★ | 60,534 | 4 / 2 | 127 | [Four055](../results/four_survey_lean.json#L1437) |

## Six and eight steps

These [eight constructions](short-cycles.md) all grow by inserting two
constant runs. Click the line number to read the decimal digit list.
The [kernel report](../results/short_cycles_lean.json) checks each starting integer.

| Base | Credit | Digits | Steps / growth | Line | Lean |
|---:|---|---:|---:|---:|---|
| [114](../results/short_cycles.json#L9) | ★ | 272 | 8 / 4 | [1](../results/short_cycles.txt#L1) | [base114](../formal/ShortCycles.lean#L20) |
| [126](../results/short_cycles.json#L32) | ★ | 182 | 8 / 4 | [2](../results/short_cycles.txt#L2) | [base126](../formal/ShortCycles.lean#L36) |
| [242](../results/short_cycles.json#L55) | ★ | 694 | 8 / 4 | [3](../results/short_cycles.txt#L3) | [base242](../formal/ShortCycles.lean#L52) |
| [668](../results/short_cycles.json#L78) | ★ | 644 | 6 / 2 | [4](../results/short_cycles.txt#L4) | [base668](../formal/ShortCycles.lean#L66) |
| [834](../results/short_cycles.json#L99) | ★ | 826 | 8 / 4 | [5](../results/short_cycles.txt#L5) | [base834](../formal/ShortCycles.lean#L82) |
| [1172](../results/short_cycles.json#L122) | ★ | 478 | 6 / 2 | [6](../results/short_cycles.txt#L6) | [base1172](../formal/ShortCycles.lean#L96) |
| [10113](../results/short_cycles.json#L143) | ★ | 190 | 6 / 2 | [7](../results/short_cycles.txt#L7) | [base10113](../formal/ShortCycles.lean#L110) |
| [33473](../results/short_cycles.json#L164) | ★ | 702 | 6 / 2 | [8](../results/short_cycles.txt#L8) | [base33473](../formal/ShortCycles.lean#L124) |

## Base five and other paired returns

**★ Tab Ye · LychrelF.** The [first 1,589-digit base-five seed](../results/quinary_heads.txt#L1)
joins the 1,622-digit row below after 69 additions. The [base-five proof](quinary.md)
covers eight returning families. The table uses the first.
The [paired search](paired-short.md) supplies another 139 rows in 138 bases.
Base 26 and 12 of the four-step bases already have entries, leaving 125 bases to add here.
Six have earlier public constructions, marked “Earlier”. In base 295 the
[two families never meet](paired-short.md#4-two-families-that-can-never-meet).

Click the base for cuts, carries and digit checksums. **Return** means additions / digits gained.
**Line** refers to the [quinary file](../results/quinary_digits.txt) or the
[paired digit file](../results/paired_digits.txt.xz). The final column links the Lean theorem
or its module in the [replay report](../results/paired_lean.json).
The large modules can be regenerated from the digits.

```sh
python3 -B -I scripts/paired_seeds.py --base 295
python3 -B -I scripts/paired_seeds.py --lean --keep build/paired
```

| Base | Credit | Digits | Return | Line | Theorem or module |
|---:|---|---:|---:|---:|---|
| [5](../results/quinary.json#L9) | ★ | 1,622 | 22 / 10 | 1 | [base5](../formal/Quinary.lean#L224) |
| [20](../results/paired_seeds.json#L7) | Earlier | 208 | 8 / 2 | 1 | [base20](../formal/PairedExamples.lean#L20) |
| [77](../results/paired_seeds.json#L68) | Earlier | 60 | 6 / 2 | 4 | [base77](../formal/PairedExamples.lean#L34) |
| [235](../results/paired_seeds.json#L127) | Earlier | 328 | 4 / 2 | 7 | [PairedSeeds33](../results/paired_lean.json#L873) |
| [295](../results/paired_seeds.json#L146) | ★ | 386 | 7 / 2 | 8 | [base295](../formal/PairedExamples.lean#L49) |
| [306](../results/paired_seeds.json#L190) | Earlier | 506 | 4 / 2 | 10 | [PairedSeeds43](../results/paired_lean.json#L1143) |
| [390](../results/paired_seeds.json#L209) | Earlier | 196 | 4 / 2 | 11 | [PairedSeeds37](../results/paired_lean.json#L982) |
| [467](../results/paired_seeds.json#L228) | Earlier | 282 | 4 / 2 | 12 | [PairedSeeds39](../results/paired_lean.json#L1036) |
| [619](../results/paired_seeds.json#L247) | ★ | 434 | 4 / 2 | 13 | [PairedSeeds34](../results/paired_lean.json#L901) |
| [1086](../results/paired_seeds.json#L304) | ★ | 434 | 4 / 2 | 16 | [PairedSeeds47](../results/paired_lean.json#L1250) |
| [1122](../results/paired_seeds.json#L342) | ★ | 706 | 4 / 2 | 18 | [PairedSeeds31](../results/paired_lean.json#L819) |
| [1398](../results/paired_seeds.json#L380) | ★ | 2,300 | 4 / 2 | 20 | [PairedSeeds53](../results/paired_lean.json#L1417) |
| [1746](../results/paired_seeds.json#L456) | ★ | 1,554 | 4 / 2 | 24 | [PairedSeeds54](../results/paired_lean.json#L1458) |
| [2234](../results/paired_seeds.json#L475) | ★ | 3,314 | 4 / 2 | 25 | [PairedSeeds45](../results/paired_lean.json#L1196) |
| [2358](../results/paired_seeds.json#L494) | ★ | 956 | 4 / 2 | 26 | [PairedSeeds54](../results/paired_lean.json#L1458) |
| [2418](../results/paired_seeds.json#L513) | ★ | 2,158 | 4 / 2 | 27 | [PairedSeeds53](../results/paired_lean.json#L1417) |
| [2526](../results/paired_seeds.json#L532) | ★ | 1,208 | 4 / 2 | 28 | [PairedSeeds54](../results/paired_lean.json#L1458) |
| [2603](../results/paired_seeds.json#L551) | ★ | 1,450 | 4 / 2 | 29 | [PairedSeeds54](../results/paired_lean.json#L1458) |
| [2786](../results/paired_seeds.json#L570) | ★ | 1,306 | 4 / 2 | 30 | [PairedSeeds54](../results/paired_lean.json#L1458) |
| [2993](../results/paired_seeds.json#L608) | ★ | 328 | 10 / 2 | 32 | [base2993](../formal/PairedExamples.lean#L67) |
| [3074](../results/paired_seeds.json#L633) | ★ | 624 | 4 / 2 | 33 | [PairedSeeds38](../results/paired_lean.json#L1009) |
| [3170](../results/paired_seeds.json#L652) | ★ | 1,656 | 4 / 2 | 34 | [PairedSeeds54](../results/paired_lean.json#L1458) |
| [3307](../results/paired_seeds.json#L671) | ★ | 2,442 | 4 / 2 | 35 | [PairedSeeds53](../results/paired_lean.json#L1417) |
| [3426](../results/paired_seeds.json#L690) | ★ | 6,268 | 4 / 2 | 36 | [PairedSeeds31](../results/paired_lean.json#L819) |
| [3595](../results/paired_seeds.json#L709) | ★ | 1,568 | 4 / 2 | 37 | [PairedSeeds54](../results/paired_lean.json#L1458) |
| [3714](../results/paired_seeds.json#L728) | ★ | 3,584 | 4 / 2 | 38 | [PairedSeeds53](../results/paired_lean.json#L1417) |
| [4154](../results/paired_seeds.json#L747) | ★ | 4,806 | 4 / 2 | 39 | [PairedSeeds48](../results/paired_lean.json#L1277) |
| [4346](../results/paired_seeds.json#L766) | ★ | 2,100 | 4 / 2 | 40 | [PairedSeeds52](../results/paired_lean.json#L1385) |
| [4466](../results/paired_seeds.json#L785) | ★ | 5,086 | 4 / 2 | 41 | [PairedSeeds52](../results/paired_lean.json#L1385) |
| [4706](../results/paired_seeds.json#L804) | ★ | 2,606 | 4 / 2 | 42 | [PairedSeeds53](../results/paired_lean.json#L1417) |
| [5315](../results/paired_seeds.json#L823) | ★ | 3,586 | 4 / 2 | 43 | [PairedSeeds46](../results/paired_lean.json#L1223) |
| [5490](../results/paired_seeds.json#L842) | ★ | 4,662 | 4 / 2 | 44 | [PairedSeeds53](../results/paired_lean.json#L1417) |
| [5762](../results/paired_seeds.json#L861) | ★ | 7,786 | 4 / 2 | 45 | [PairedSeeds52](../results/paired_lean.json#L1385) |
| [6259](../results/paired_seeds.json#L880) | ★ | 2,348 | 4 / 2 | 46 | [PairedSeeds53](../results/paired_lean.json#L1417) |
| [6882](../results/paired_seeds.json#L899) | ★ | 13,290 | 4 / 2 | 47 | [PairedSeeds37](../results/paired_lean.json#L982) |
| [6962](../results/paired_seeds.json#L918) | ★ | 1,608 | 4 / 2 | 48 | [PairedSeeds54](../results/paired_lean.json#L1458) |
| [6966](../results/paired_seeds.json#L937) | ★ | 3,574 | 4 / 2 | 49 | [PairedSeeds53](../results/paired_lean.json#L1417) |
| [7346](../results/paired_seeds.json#L956) | ★ | 14,340 | 4 / 2 | 50 | [PairedSeeds51](../results/paired_lean.json#L1357) |
| [7610](../results/paired_seeds.json#L975) | ★ | 14,608 | 4 / 2 | 51 | [PairedSeeds39](../results/paired_lean.json#L1036) |
| [9606](../results/paired_seeds.json#L994) | ★ | 4,036 | 4 / 2 | 52 | [PairedSeeds53](../results/paired_lean.json#L1417) |
| [11190](../results/paired_seeds.json#L1013) | ★ | 4,794 | 4 / 2 | 53 | [PairedSeeds52](../results/paired_lean.json#L1385) |
| [11954](../results/paired_seeds.json#L1032) | ★ | 5,084 | 4 / 2 | 54 | [PairedSeeds52](../results/paired_lean.json#L1385) |
| [12755](../results/paired_seeds.json#L1051) | ★ | 1,384 | 4 / 2 | 55 | [PairedSeeds53](../results/paired_lean.json#L1417) |
| [13266](../results/paired_seeds.json#L1070) | ★ | 8,554 | 4 / 2 | 56 | [PairedSeeds33](../results/paired_lean.json#L873) |
| [14006](../results/paired_seeds.json#L1089) | ★ | 17,284 | 4 / 2 | 57 | [PairedSeeds45](../results/paired_lean.json#L1196) |
| [14646](../results/paired_seeds.json#L1108) | ★ | 2,146 | 4 / 2 | 58 | [PairedSeeds53](../results/paired_lean.json#L1417) |
| [14690](../results/paired_seeds.json#L1127) | ★ | 1,652 | 4 / 2 | 59 | [PairedSeeds54](../results/paired_lean.json#L1458) |
| [15026](../results/paired_seeds.json#L1146) | ★ | 28,944 | 4 / 2 | 60 | [PairedSeeds42](../results/paired_lean.json#L1116) |
| [15570](../results/paired_seeds.json#L1165) | ★ | 8,396 | 4 / 2 | 61 | [PairedSeeds52](../results/paired_lean.json#L1385) |
| [15746](../results/paired_seeds.json#L1184) | ★ | 3,978 | 4 / 2 | 62 | [PairedSeeds53](../results/paired_lean.json#L1417) |
| [16866](../results/paired_seeds.json#L1203) | ★ | 25,148 | 4 / 2 | 63 | [PairedSeeds49](../results/paired_lean.json#L1304) |
| [17978](../results/paired_seeds.json#L1222) | ★ | 35,920 | 4 / 2 | 64 | [PairedSeeds35](../results/paired_lean.json#L928) |
| [19346](../results/paired_seeds.json#L1241) | ★ | 27,410 | 4 / 2 | 65 | [PairedSeeds43](../results/paired_lean.json#L1143) |
| [19398](../results/paired_seeds.json#L1260) | ★ | 2,466 | 4 / 2 | 66 | [PairedSeeds53](../results/paired_lean.json#L1417) |
| [20226](../results/paired_seeds.json#L1279) | ★ | 33,618 | 4 / 2 | 67 | [PairedSeeds38](../results/paired_lean.json#L1009) |
| [21506](../results/paired_seeds.json#L1298) | ★ | 40,452 | 4 / 2 | 68 | [PairedSeeds31](../results/paired_lean.json#L819) |
| [22494](../results/paired_seeds.json#L1317) | ★ | 25,662 | 4 / 2 | 69 | [PairedSeeds48](../results/paired_lean.json#L1277) |
| [22874](../results/paired_seeds.json#L1336) | ★ | 624 | 4 / 2 | 70 | [PairedSeeds42](../results/paired_lean.json#L1116) |
| [23235](../results/paired_seeds.json#L1355) | ★ | 38,516 | 4 / 2 | 71 | [PairedSeeds33](../results/paired_lean.json#L873) |
| [23990](../results/paired_seeds.json#L1374) | ★ | 7,492 | 4 / 2 | 72 | [PairedSeeds50](../results/paired_lean.json#L1330) |
| [24186](../results/paired_seeds.json#L1393) | ★ | 1,916 | 4 / 2 | 73 | [PairedSeeds53](../results/paired_lean.json#L1417) |
| [27038](../results/paired_seeds.json#L1431) | ★ | 36,562 | 4 / 2 | 75 | [PairedSeeds34](../results/paired_lean.json#L901) |
| [27506](../results/paired_seeds.json#L1450) | ★ | 43,748 | 4 / 2 | 76 | [PairedSeeds30](../results/paired_lean.json#L793) |
| [28482](../results/paired_seeds.json#L1469) | ★ | 25,676 | 4 / 2 | 77 | [PairedSeeds47](../results/paired_lean.json#L1250) |
| [29186](../results/paired_seeds.json#L1488) | ★ | 17,042 | 4 / 2 | 78 | [PairedSeeds46](../results/paired_lean.json#L1223) |
| [29282](../results/paired_seeds.json#L1507) | ★ | 35,534 | 4 / 2 | 79 | [PairedSeeds36](../results/paired_lean.json#L954) |
| [29426](../results/paired_seeds.json#L1526) | ★ | 7,574 | 4 / 2 | 80 | [PairedSeeds32](../results/paired_lean.json#L846) |
| [30866](../results/paired_seeds.json#L1545) | ★ | 1,842 | 4 / 2 | 81 | [PairedSeeds54](../results/paired_lean.json#L1458) |
| [31538](../results/paired_seeds.json#L1564) | ★ | 26,810 | 4 / 2 | 82 | [PairedSeeds44](../results/paired_lean.json#L1170) |
| [32498](../results/paired_seeds.json#L1583) | ★ | 8,128 | 4 / 2 | 83 | [PairedSeeds52](../results/paired_lean.json#L1385) |
| [33746](../results/paired_seeds.json#L1602) | ★ | 39,798 | 4 / 2 | 84 | [PairedSeeds32](../results/paired_lean.json#L846) |
| [33890](../results/paired_seeds.json#L1621) | ★ | 26,798 | 4 / 2 | 85 | [PairedSeeds45](../results/paired_lean.json#L1196) |
| [34110](../results/paired_seeds.json#L1640) | ★ | 29,080 | 4 / 2 | 86 | [PairedSeeds41](../results/paired_lean.json#L1090) |
| [36050](../results/paired_seeds.json#L1659) | ★ | 32,610 | 4 / 2 | 87 | [PairedSeeds39](../results/paired_lean.json#L1036) |
| [36066](../results/paired_seeds.json#L1678) | ★ | 50,816 | 4 / 2 | 88 | [PairedSeeds25](../results/paired_lean.json#L666) |
| [40254](../results/paired_seeds.json#L1697) | ★ | 15,694 | 4 / 2 | 89 | [PairedSeeds40](../results/paired_lean.json#L1063) |
| [40370](../results/paired_seeds.json#L1716) | ★ | 79,740 | 4 / 2 | 90 | [PairedSeeds11](../results/paired_lean.json#L316) |
| [41682](../results/paired_seeds.json#L1735) | ★ | 45,406 | 4 / 2 | 91 | [PairedSeeds29](../results/paired_lean.json#L767) |
| [41826](../results/paired_seeds.json#L1754) | ★ | 61,590 | 4 / 2 | 92 | [PairedSeeds23](../results/paired_lean.json#L616) |
| [42162](../results/paired_seeds.json#L1773) | ★ | 17,900 | 4 / 2 | 93 | [PairedSeeds42](../results/paired_lean.json#L1116) |
| [44946](../results/paired_seeds.json#L1792) | ★ | 75,668 | 4 / 2 | 94 | [PairedSeeds14](../results/paired_lean.json#L391) |
| [45186](../results/paired_seeds.json#L1811) | ★ | 74,810 | 4 / 2 | 95 | [PairedSeeds15](../results/paired_lean.json#L416) |
| [45266](../results/paired_seeds.json#L1830) | ★ | 63,500 | 4 / 2 | 96 | [PairedSeeds22](../results/paired_lean.json#L591) |
| [46170](../results/paired_seeds.json#L1849) | ★ | 20,978 | 4 / 2 | 97 | [PairedSeeds47](../results/paired_lean.json#L1250) |
| [47450](../results/paired_seeds.json#L1868) | ★ | 1,898 | 4 / 2 | 98 | [PairedSeeds53](../results/paired_lean.json#L1417) |
| [47966](../results/paired_seeds.json#L1887) | ★ | 20,400 | 4 / 2 | 99 | [PairedSeeds44](../results/paired_lean.json#L1170) |
| [48306](../results/paired_seeds.json#L1906) | ★ | 85,474 | 4 / 2 | 100 | [PairedSeeds10](../results/paired_lean.json#L291) |
| [48446](../results/paired_seeds.json#L1925) | ★ | 25,044 | 4 / 2 | 101 | [PairedSeeds50](../results/paired_lean.json#L1330) |
| [50558](../results/paired_seeds.json#L1944) | ★ | 14,938 | 4 / 2 | 102 | [PairedSeeds50](../results/paired_lean.json#L1330) |
| [52482](../results/paired_seeds.json#L1963) | ★ | 74,422 | 4 / 2 | 103 | [PairedSeeds16](../results/paired_lean.json#L441) |
| [54110](../results/paired_seeds.json#L1982) | ★ | 19,530 | 4 / 2 | 104 | [PairedSeeds43](../results/paired_lean.json#L1143) |
| [54786](../results/paired_seeds.json#L2001) | ★ | 63,874 | 4 / 2 | 105 | [PairedSeeds21](../results/paired_lean.json#L566) |
| [55286](../results/paired_seeds.json#L2020) | ★ | 68,108 | 4 / 2 | 106 | [PairedSeeds17](../results/paired_lean.json#L466) |
| [56762](../results/paired_seeds.json#L2039) | ★ | 2,770 | 4 / 2 | 107 | [PairedSeeds36](../results/paired_lean.json#L954) |
| [56798](../results/paired_seeds.json#L2058) | ★ | 66,326 | 4 / 2 | 108 | [PairedSeeds18](../results/paired_lean.json#L491) |
| [57330](../results/paired_seeds.json#L2077) | ★ | 16,992 | 4 / 2 | 109 | [PairedSeeds48](../results/paired_lean.json#L1277) |
| [59774](../results/paired_seeds.json#L2096) | ★ | 30,640 | 4 / 2 | 110 | [PairedSeeds40](../results/paired_lean.json#L1063) |
| [59834](../results/paired_seeds.json#L2115) | ★ | 47,428 | 4 / 2 | 111 | [PairedSeeds28](../results/paired_lean.json#L741) |
| [62354](../results/paired_seeds.json#L2134) | ★ | 91,116 | 4 / 2 | 112 | [PairedSeeds09](../results/paired_lean.json#L266) |
| [63026](../results/paired_seeds.json#L2153) | ★ | 105,438 | 4 / 2 | 113 | [PairedSeeds06](../results/paired_lean.json#L191) |
| [64290](../results/paired_seeds.json#L2172) | ★ | 104,602 | 4 / 2 | 114 | [PairedSeeds07](../results/paired_lean.json#L216) |
| [65798](../results/paired_seeds.json#L2191) | ★ | 13,016 | 4 / 2 | 115 | [PairedSeeds38](../results/paired_lean.json#L1009) |
| [65970](../results/paired_seeds.json#L2210) | ★ | 78,954 | 4 / 2 | 116 | [PairedSeeds12](../results/paired_lean.json#L341) |
| [66546](../results/paired_seeds.json#L2229) | ★ | 64,282 | 4 / 2 | 117 | [PairedSeeds19](../results/paired_lean.json#L516) |
| [66930](../results/paired_seeds.json#L2248) | ★ | 22,050 | 4 / 2 | 118 | [PairedSeeds49](../results/paired_lean.json#L1304) |
| [68666](../results/paired_seeds.json#L2267) | ★ | 64,074 | 4 / 2 | 119 | [PairedSeeds20](../results/paired_lean.json#L541) |
| [69747](../results/paired_seeds.json#L2286) | ★ | 23,946 | 4 / 2 | 120 | [PairedSeeds51](../results/paired_lean.json#L1357) |
| [72146](../results/paired_seeds.json#L2305) | ★ | 141,392 | 4 / 2 | 121 | [PairedSeeds03](../results/paired_lean.json#L116) |
| [72542](../results/paired_seeds.json#L2324) | ★ | 91,362 | 4 / 2 | 122 | [PairedSeeds08](../results/paired_lean.json#L241) |
| [73214](../results/paired_seeds.json#L2343) | ★ | 8,524 | 4 / 2 | 123 | [PairedSeeds51](../results/paired_lean.json#L1357) |
| [75098](../results/paired_seeds.json#L2362) | ★ | 49,526 | 4 / 2 | 124 | [PairedSeeds27](../results/paired_lean.json#L716) |
| [75206](../results/paired_seeds.json#L2381) | ★ | 10,460 | 4 / 2 | 125 | [PairedSeeds34](../results/paired_lean.json#L901) |
| [75762](../results/paired_seeds.json#L2400) | ★ | 143,902 | 4 / 2 | 126 | [PairedSeeds01](../results/paired_lean.json#L66) |
| [76742](../results/paired_seeds.json#L2419) | ★ | 26,616 | 4 / 2 | 127 | [PairedSeeds46](../results/paired_lean.json#L1223) |
| [78170](../results/paired_seeds.json#L2438) | ★ | 18,358 | 4 / 2 | 128 | [PairedSeeds41](../results/paired_lean.json#L1090) |
| [78650](../results/paired_seeds.json#L2457) | ★ | 54,106 | 4 / 2 | 129 | [PairedSeeds24](../results/paired_lean.json#L641) |
| [81410](../results/paired_seeds.json#L2476) | ★ | 6,122 | 4 / 2 | 130 | [PairedSeeds52](../results/paired_lean.json#L1385) |
| [81458](../results/paired_seeds.json#L2495) | ★ | 50,260 | 4 / 2 | 131 | [PairedSeeds26](../results/paired_lean.json#L691) |
| [88890](../results/paired_seeds.json#L2514) | ★ | 78,082 | 4 / 2 | 132 | [PairedSeeds13](../results/paired_lean.json#L366) |
| [90014](../results/paired_seeds.json#L2533) | ★ | 11,546 | 4 / 2 | 133 | [PairedSeeds35](../results/paired_lean.json#L928) |
| [91075](../results/paired_seeds.json#L2552) | ★ | 3,566 | 4 / 2 | 134 | [PairedSeeds53](../results/paired_lean.json#L1417) |
| [91226](../results/paired_seeds.json#L2571) | ★ | 127,874 | 4 / 2 | 135 | [PairedSeeds04](../results/paired_lean.json#L141) |
| [93558](../results/paired_seeds.json#L2590) | ★ | 142,116 | 4 / 2 | 136 | [PairedSeeds02](../results/paired_lean.json#L91) |
| [96182](../results/paired_seeds.json#L2609) | ★ | 123,562 | 4 / 2 | 137 | [PairedSeeds05](../results/paired_lean.json#L166) |
| [96638](../results/paired_seeds.json#L2628) | ★ | 33,940 | 4 / 2 | 138 | [PairedSeeds37](../results/paired_lean.json#L982) |
| [99314](../results/paired_seeds.json#L2647) | ★ | 158,376 | 4 / 2 | 139 | [PairedSeeds00](../results/paired_lean.json#L41) |

## Additional kernel-checked seeds

**★ Tab Ye · LychrelF.** The [return search](return-minima.md)
adds 62 bases, including 33 odd bases, to the earlier catalogue.
The [eight- and nine-step batch](../results/return_lean.json) covers
seven bases. The [single-overflow batch](../results/single_lean.json)
adds another 54. The [extended nine-step census](../results/nine_lean.json)
adds base 146866329. Each base links to the actual digits and each theorem
to its Lean source. For large files use the commands below. Digits are
given in decimal, most significant first.

**Return** gives the number of additions and the number of new digits
in one period. Insert any number of copies of the **middle digit** at
the midpoint of the listed seed. The return and the mismatches hold
for every such length. Base 802 has a second seed in the digit file.
The table shows the one selected for kernel replay.

~~~sh
python3 -B -I scripts/return_seeds.py --base 802
python3 -B -I scripts/single_census.py --base 106642
python3 -B -I scripts/return_nine.py --base 146866329
~~~

| Base | Credit | Digits | Return | Middle digit | Lean proof |
|---:|---|---:|---:|---:|---|
| [426](../results/return_seeds.json#L4) | ★ | 1,610 | 8 / 4 | 85 | [base426](../formal/ReturnSeeds.lean#L20) |
| [802](../results/return_seeds.json#L93) | ★ | 232 | 8 / 2 | 534 | [base802](../formal/ReturnSeeds.lean#L36) |
| [2313](../results/return_seeds.json#L162) | ★ | 582 | 8 / 2 | 408 | [base2313](../formal/ReturnSeeds.lean#L52) |
| [21387](../results/return_seeds.json#L208) | ★ | 224 | 8 / 2 | 17612 | [base21387](../formal/ReturnSeeds.lean#L68) |
| [95660](../results/return_seeds.json#L239) | ★ | 2,880 | 8 / 2 | 78778 | [base95660](../formal/ReturnSeeds.lean#L84) |
| [106642](../results/single_seeds.json#L4) | ★ | 260 | 4 / 1 | 71094 | [base106642](../formal/SingleSeeds.lean#L20) |
| [135826](../results/single_seeds.json#L32) | ★ | 112 | 4 / 1 | 108660 | [base135826](../formal/SingleSeeds.lean#L36) |
| [149383](../results/single_seeds.json#L54) | ★ | 474 | 4 / 1 | 99588 | [base149383](../formal/SingleSeeds.lean#L52) |
| [216676](../results/single_seeds.json#L91) | ★ | 134 | 4 / 1 | 187785 | [base216676](../formal/SingleSeeds.lean#L68) |
| [217423](../results/single_seeds.json#L114) | ★ | 64 | 4 / 1 | 144948 | [base217423](../formal/SingleSeeds.lean#L84) |
| [219826](../results/single_seeds.json#L134) | ★ | 36 | 4 / 1 | 117240 | [base219826](../formal/SingleSeeds.lean#L100) |
| [255651](../results/single_seeds.json#L153) | ★ | 36 | 4 / 1 | 153390 | [base255651](../formal/SingleSeeds.lean#L116) |
| [266689](../results/single_seeds.json#L172) | ★ | 150 | 4 / 1 | 88896 | [base266689](../formal/SingleSeeds.lean#L132) |
| [292006](../results/single_seeds.json#L196) | ★ | 484 | 6 / 1 | 194670 | [base292006](../formal/SingleSeeds.lean#L152) |
| [385201](../results/single_seeds.json#L236) | ★ | 152 | 4 / 1 | 154080 | [base385201](../formal/SingleSeeds.lean#L168) |
| [393121](../results/single_seeds.json#L260) | ★ | 80 | 6 / 1 | 131040 | [base393121](../formal/SingleSeeds.lean#L188) |
| [406201](../results/single_seeds.json#L283) | ★ | 390 | 4 / 1 | 162480 | [base406201](../formal/SingleSeeds.lean#L204) |
| [421951](../results/single_seeds.json#L317) | ★ | 60 | 4 / 1 | 337560 | [base421951](../formal/SingleSeeds.lean#L220) |
| [475576](../results/single_seeds.json#L337) | ★ | 184 | 4 / 1 | 190230 | [base475576](../formal/SingleSeeds.lean#L236) |
| [478826](../results/single_seeds.json#L362) | ★ | 110 | 4 / 1 | 191530 | [base478826](../formal/SingleSeeds.lean#L252) |
| [523909](../results/single_seeds.json#L384) | ★ | 36 | 6 / 1 | 257796 | [base523909](../formal/SingleSeeds.lean#L272) |
| [567811](../results/single_seeds.json#L405) | ★ | 1,214 | 6 / 1 | 252360 | [base567811](../formal/SingleSeeds.lean#L292) |
| [671311](../results/single_seeds.json#L475) | ★ | 86 | 4 / 1 | 223770 | [base671311](../formal/SingleSeeds.lean#L308) |
| [673264](../results/single_seeds.json#L496) | ★ | 288 | 4 / 1 | 448842 | [base673264](../formal/SingleSeeds.lean#L324) |
| [893071](../results/single_seeds.json#L525) | ★ | 42 | 4 / 1 | 595380 | [base893071](../formal/SingleSeeds.lean#L340) |
| [999703](../results/single_seeds.json#L544) | ★ | 872 | 6 / 1 | 111078 | [base999703](../formal/SingleSeeds.lean#L360) |
| [1721431](../results/single_seeds.json#L600) | ★ | 384 | 4 / 1 | 1147620 | [base1721431](../formal/SingleSeeds.lean#L376) |
| [2027440](../results/single_seeds.json#L633) | ★ | 204 | 4 / 1 | 675813 | [base2027440](../formal/SingleSeeds.lean#L392) |
| [2160426](../results/single_seeds.json#L659) | ★ | 252 | 4 / 1 | 432085 | [base2160426](../formal/SingleSeeds.lean#L408) |
| [2337826](../results/single_seeds.json#L687) | ★ | 162 | 8 / 1 | 1402695 | [base2337826](../formal/SingleSeeds.lean#L432) |
| [2539441](../results/single_seeds.json#L715) | ★ | 36 | 4 / 1 | 846480 | [base2539441](../formal/SingleSeeds.lean#L448) |
| [2850409](../results/single_seeds.json#L734) | ★ | 694 | 4 / 1 | 1900272 | [base2850409](../formal/SingleSeeds.lean#L464) |
| [2940801](../results/single_seeds.json#L780) | ★ | 260 | 4 / 1 | 588160 | [base2940801](../formal/SingleSeeds.lean#L480) |
| [3941926](../results/single_seeds.json#L808) | ★ | 260 | 4 / 1 | 788385 | [base3941926](../formal/SingleSeeds.lean#L496) |
| [4157576](../results/single_seeds.json#L836) | ★ | 284 | 4 / 1 | 1663030 | [base4157576](../formal/SingleSeeds.lean#L512) |
| [4538551](../results/single_seeds.json#L865) | ★ | 594 | 4 / 1 | 907710 | [base4538551](../formal/SingleSeeds.lean#L528) |
| [4572451](../results/single_seeds.json#L907) | ★ | 114 | 4 / 1 | 1828980 | [base4572451](../formal/SingleSeeds.lean#L544) |
| [4598176](../results/single_seeds.json#L929) | ★ | 122 | 4 / 1 | 919635 | [base4598176](../formal/SingleSeeds.lean#L560) |
| [5175026](../results/single_seeds.json#L952) | ★ | 198 | 4 / 1 | 3105015 | [base5175026](../formal/SingleSeeds.lean#L576) |
| [5191951](../results/single_seeds.json#L978) | ★ | 404 | 4 / 1 | 4153560 | [base5191951](../formal/SingleSeeds.lean#L592) |
| [5430826](../results/single_seeds.json#L1012) | ★ | 34 | 4 / 1 | 2172330 | [base5430826](../formal/SingleSeeds.lean#L608) |
| [5527651](../results/single_seeds.json#L1031) | ★ | 156 | 4 / 1 | 3316590 | [base5527651](../formal/SingleSeeds.lean#L624) |
| [6171426](../results/single_seeds.json#L1055) | ★ | 120 | 4 / 1 | 1234285 | [base6171426](../formal/SingleSeeds.lean#L640) |
| [6291576](../results/single_seeds.json#L1077) | ★ | 140 | 4 / 1 | 5033260 | [base6291576](../formal/SingleSeeds.lean#L656) |
| [6632956](../results/single_seeds.json#L1100) | ★ | 60 | 6 / 1 | 2210985 | [base6632956](../formal/SingleSeeds.lean#L676) |
| [6674167](../results/single_seeds.json#L1122) | ★ | 122 | 8 / 1 | 3140784 | [base6674167](../formal/SingleSeeds.lean#L700) |
| [6921451](../results/single_seeds.json#L1149) | ★ | 810 | 4 / 1 | 2768580 | [base6921451](../formal/SingleSeeds.lean#L716) |
| [7146451](../results/single_seeds.json#L1200) | ★ | 332 | 4 / 1 | 2858580 | [base7146451](../formal/SingleSeeds.lean#L732) |
| [7203367](../results/single_seeds.json#L1231) | ★ | 244 | 4 / 1 | 2401122 | [base7203367](../formal/SingleSeeds.lean#L748) |
| [7209401](../results/single_seeds.json#L1259) | ★ | 312 | 4 / 1 | 4325640 | [base7209401](../formal/SingleSeeds.lean#L764) |
| [7269886](../results/single_seeds.json#L1289) | ★ | 412 | 6 / 1 | 1730925 | [base7269886](../formal/SingleSeeds.lean#L784) |
| [8452657](../results/single_seeds.json#L1326) | ★ | 468 | 4 / 1 | 2817552 | [base8452657](../formal/SingleSeeds.lean#L800) |
| [8799976](../results/single_seeds.json#L1363) | ★ | 94 | 4 / 1 | 4106655 | [base8799976](../formal/SingleSeeds.lean#L816) |
| [8896576](../results/single_seeds.json#L1384) | ★ | 614 | 4 / 1 | 3558630 | [base8896576](../formal/SingleSeeds.lean#L832) |
| [8908426](../results/single_seeds.json#L1427) | ★ | 36 | 8 / 1 | 2375580 | [base8908426](../formal/SingleSeeds.lean#L856) |
| [9016801](../results/single_seeds.json#L1450) | ★ | 298 | 8 / 1 | 7213440 | [base9016801](../formal/SingleSeeds.lean#L880) |
| [9062826](../results/single_seeds.json#L1484) | ★ | 50 | 4 / 1 | 3625130 | [base9062826](../formal/SingleSeeds.lean#L896) |
| [9064297](../results/single_seeds.json#L1504) | ★ | 460 | 4 / 1 | 6042864 | [base9064297](../formal/SingleSeeds.lean#L912) |
| [9715402](../results/single_seeds.json#L1541) | ★ | 304 | 4 / 1 | 6476934 | [base9715402](../formal/SingleSeeds.lean#L928) |
| [15718074](../results/return_seeds.json#L380) | ★ | 24,030 | 9 / 1 | 6736317 | [base15718074](../formal/ReturnSeeds.lean#L110) |
| [134216195](../results/return_seeds.json#L1404) | ★ | 238 | 9 / 1 | 133690886 | [base134216195](../formal/ReturnSeeds.lean#L136) |
| [146866329](../results/nine_seeds.json#L4) | ★ | 22,362 | 9 / 1 | 20980904 | [base146866329](../formal/NineSeeds.lean#L30) |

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
| [9](../results/ordinary_catalog.json#L73) | Earlier + ★ | 99 | 10 / 4 | Paired | [base9](verified/catalogue/Seeds11.lean#L161) |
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
an infinite orbit from each displayed $A_1$. The last column gives the length and proof
for the seed checked by both kernels. In bases 98, 950, 1106, 1538 and 1634 that seed
is one digit longer than the original construction. Both lengths are shown.

| Base | Credit | Digits in $A_1$ | Derivation | Data | Checked digits and proof |
|---:|---|---:|---|---|---|
| 50 | Earlier | 80 | [Proof](extended-base-shell-families.md) | [Certificate](../results/extended_base_shell_families.json) | [80](../results/paired_seeds.json#L49) · [PairedSeeds33](../results/paired_lean.json#L873) |
| 98 | Earlier | 89 | [Proof](extended-base-shell-families.md) | [Certificate](../results/extended_base_shell_families.json) | [90](../results/paired_seeds.json#L89) · [PairedSeeds32](../results/paired_lean.json#L846) |
| 146 | Earlier + ★ | 166 | [Proof](extended-base-shell-families.md) | [Certificate](../results/extended_base_shell_families.json) | [166](../results/paired_seeds.json#L108) · [PairedSeeds36](../results/paired_lean.json#L954) |
| 950 | ★ | 1,265 | [Proof](discovered-shell-families.md) | [Certificate](../results/discovered_shell_families.json) | [1,266](../results/paired_seeds.json#L266) · [PairedSeeds54](../results/paired_lean.json#L1458) |
| 1010 | ★ | 1,478 | [Proof](discovered-shell-families.md) | [Certificate](../results/discovered_shell_families.json) | [1,478](../results/paired_seeds.json#L285) · [PairedSeeds54](../results/paired_lean.json#L1458) |
| 1106 | ★ | 1,095 | [Proof](discovered-shell-families.md) | [Certificate](../results/discovered_shell_families.json) | [1,096](../results/paired_seeds.json#L323) · [PairedSeeds40](../results/paired_lean.json#L1063) |
| 1286 | ★ | 2,416 | [Proof](base1286-shell-family.md) | [Certificate](../results/base1286_shell_family.json) | [2,416](../results/paired_seeds.json#L361) · [PairedSeeds53](../results/paired_lean.json#L1417) |
| 1502 | ★ | 1,852 | [Proof](discovered-shell-families.md) | [Certificate](../results/discovered_shell_families.json) | [1,852](../results/paired_seeds.json#L399) · [PairedSeeds54](../results/paired_lean.json#L1458) |
| 1538 | ★ | 2,039 | [Proof](discovered-shell-families.md) | [Certificate](../results/discovered_shell_families.json) | [2,040](../results/paired_seeds.json#L418) · [PairedSeeds29](../results/paired_lean.json#L767) |
| 1634 | ★ | 433 | [Proof](discovered-shell-families.md) | [Certificate](../results/discovered_shell_families.json) | [434](../results/paired_seeds.json#L437) · [PairedSeeds51](../results/paired_lean.json#L1357) |
| 2906 | ★ | 3,740 | [Proof](base2906-smt-family.md) | [Certificate](../results/base2906_shell_family.json) | [3,740](../results/paired_seeds.json#L589) · [PairedSeeds30](../results/paired_lean.json#L793) |
| 27026 | ★ | 9,008 | [Proof](parametric-core-layers.md#5-exact-outer-arithmetic-and-the-ordinary-base-27026-family) | [Certificate](../results/parametric_discovered_shell_family.json) | [9,008](../results/paired_seeds.json#L1412) · [PairedSeeds36](../results/paired_lean.json#L954) |
| 4073906 | ★ | 1,583,958 | [Proof](base4073906-shell-family.md) | [Certificate](../results/base4073906_shell_family.json) | [1,583,958](../results/block_seed.json) · [Lean](../formal/BlockReverse.lean) |

The [full base-4073906 digit file](../results/base4073906_seed_digits.txt.gz)
has one digit per line. The [separate audit](base4073906-shell-review.md)
explains how to reproduce the certificate. The [block proof](results.md#a-long-proof-in-base-4073906)
checks the entire family in Lean and Nanoda. For the other rows look for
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
| 20, 77, 235, 306, 390, 467 | [Published constructions and credits from dew-web](https://github.com/dew-web/lychrel-self-similar#readme), including the earlier base-20 work of taco-jpg. The counts here use the seeds checked in this repository. |
