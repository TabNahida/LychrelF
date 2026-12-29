# How much middle is needed for two or three 53-step returns?

**English** · [简体中文](decimal-centers.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** Among the two collections of decimal ends below, the shortest middle giving two returns has four digits. Exactly **124** integers attain that minimum. Three returns first occur with eight digits. In that case **3,946** integers recover the digits at both ends and all of them [meet at their third image](decimal-fibre.md).

## 1. Which ends are fixed?

Write $T$ for decimal reverse-and-add, continuing through palindromes. Take either the [50,036-pair reference](../results/decimal_50036.txt) or the [55,143-pair reference](../results/decimal_55143.txt). Its depth is $D$. Choose a phase $0\le t<53$ and a depth $3\le d\le D$. Keep the first and last $d$ digits of the reference after $t$ additions. Between them place any $m$ digits, including leading zeros.

A return compares $T^{53j}x$ with the new starting integer $x$. We require success for every $j$ from 1 through the stated number of rounds. The weaker test checks the sums of opposite digits. The stronger one checks both digits separately. This search ranges over all the indicated cuts, with $0\le m\le8$. The minimum changes if the depth restriction is removed. At depth one, even some three-digit middles give two returns.

## 2. All 124 shortest examples

Use the first reference at $d=49822$. Select a row and split each sum into two decimal digits in either order. The outer sum uses the first and last middle digits. All 124 starts have 99,648 digits. The final column gives the number of additions needed to reach the same 99,649-digit integer, whose middle is `34543`.

| Phase | Outer sum | Inner sum | One middle | Starts | Steps to meet |
|---:|---:|---:|---|---:|---:|
| 20 | 14 | 5 | `5059` | 30 | 5 |
| 21 | 8 | 11 | `0298` | 72 | 4 |
| 22 | 17 | 3 | `8039` | 8 | 3 |
| 22 | 12 | 17 | `3899` | 14 | 3 |

The [first example](../results/decimal_49822.txt) recovers the outer digits at steps 53 and 106. Step 159 keeps 49,816 leading digits and 49,815 trailing digits. Every row keeps exactly 49,815 pair sums at that step. The [Lean proof for the cohort](../formal/DecimalCohorts.lean) uses [one long orbit](../formal/DecimalDoubleReturn.lean) and the short paths to the common integer.

## 3. Counting integers only once

These counts are cumulative in the allowed middle length. At a fixed cut all splittings of one profile give the same first image. With $r=\lfloor m/2\rfloor$, a profile records the sums $q_0,\ldots,q_{r-1}$ and the middle digit if present. Its multiplicity is $\prod_i(10-|9-q_i|)$.

| Maximum $m$ | Two rounds, sums | Two rounds, digits | Three rounds, sums | Three rounds, digits |
|---:|---:|---:|---:|---:|
| 0–3 | 0 | 0 | 0 | 0 |
| 4 | 124 | 124 | 0 | 0 |
| 5 | 1,235 | 1,235 | 0 | 0 |
| 6 | 14,717 | 14,465 | 0 | 0 |
| 7 | 143,767 | 139,586 | 0 | 0 |
| 8 | 1,983,407 | 1,849,977 | 7,433 | 3,946 |

At a given total width count only the shallowest permitted cut. Moving the cut out one pair preserves every earlier success and moves that pair into the middle. The first and last three digits identify the phase within a reference. Phase $t$ of the second reference agrees with phase $t+9$ of the first, taken modulo 53, to a depth between 45,258 and 45,263. Count the shared cases just once. [The report](../results/decimal_centers.json) gives all 53 overlap depths.

## 4. Verification

Across the two searches there are 1,170,380,353,275 choices of reference, depth, phase, length and profile. [CUDA](../scripts/cuda_centers.cu) checks the first round. A separate [C++ implementation](../scripts/decimal_splices.cpp) checks all reported first-round successes and continues them. [Python](../scripts/decimal_centers.py) replays the [2,771 and 2,959 surviving records](../results/decimal_centers.txt) with full-width arithmetic via the native orbit program and checks the 2,486 shared records. The flags record digit agreement on each round of successful sum agreement.

The [single-orbit](../results/decimal_double_lean.json) and [124-start](../results/decimal_cohorts_lean.json) certificates were replayed by two kernels. The lower bound on the required middle length uses the exhaustive search. The final command regenerates that search and repeats the enumeration through four digits on the CPU.

```sh
xmake -b decimal_orbit
xmake -b decimal_splices
python3 -B -I scripts/decimal_centers.py
python3 -B -I scripts/decimal_cohorts.py --lean
python3 -B -m unittest tests.test_decimal_centers
xmake -b cuda_centers
python3 -B -I scripts/decimal_centers.py --rebuild --cpu-through 4
```
