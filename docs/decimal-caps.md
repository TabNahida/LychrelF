# How small can the largest gap be in seven decimal returns?

**English** · [简体中文](decimal-caps.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** At steps 0, 12, 24, …, 72 the decimal lengths of this number grow from 162 to 180. Compare each term with the next. Their ends agree on **71, 75, 75, 75, 75 and 77 pairs**. On the shorter term of each comparison, only **20, 15, 18, 21, 24 and 23** digits remain between the matching ends.

```text
313602773504129608457536089817072860610120860610120860610120860610120863000000000736930210959021916959021916959021916959021916959271708090625755795922504287106412
```

Could a different starting integer leave at most 23 digits at every comparison? **No**, even if only the sums of opposite digits have to match. This example is the least integer attaining the six-round optimum with literal matches.

A seventh comparison raises the optimum to **29 digits**. The least literal minimizer now has 161 digits. Its seven successive depths are 71, 72, 76, 74, 74, 75 and 75 pairs. The first gap is 19 and the seventh reaches 29.

```text
10466830773031771866859504938046405684825405684825405684825405684825405800000200780939754955055185855055185855055185855055185855046518295058585780880214770276650
```

## 1. The first seven minima

Use ordinary reverse-and-add, continuing through palindromes. As in the [first three rounds](decimal-tracking.md), compare observations at times $12j$ and $12(j+1)$ for $0\le j<R$. At each comparison choose a depth $d_j\ge71$ of nonoverlapping pairs. The earlier word has width $w+3j$. Minimize

```math
M=\max_{0\le j<R}(w+3j-2d_j).
```

| Rounds | Minimum for both tests | Profiles for sums | Profiles for literal digits | Shortest width for sums | Shortest width for digits |
|---:|---:|---:|---:|---:|---:|
| 1 | 0 | — | — | 146 | 146 |
| 2 | 4 | — | — | 145 | 145 |
| 3 | 10 | — | — | 150 | 150 |
| 4 | 16 | 106 | 82 | 153 | 155 |
| 5 | 21 | 5,040 | 4,603 | 153 | 153 |
| 6 | 24 | 891 | 568 | 162 | 162 |
| 7 | **29** | 419 | 419 | 161 | 161 |

Widths in this table are restricted to inputs attaining the minimum $M$. This explains why five rounds can start at a smaller width than four rounds. The five-round problem allows a gap of 21. Four rounds with that same allowance are much easier. [Initial gaps at fixed depth](decimal-fixed.md) give another sequence.

## 2. Every width attaining the minimum

These are the counts for literal digit matches. Use any integer $k\ge0$. The [full tables](../results/decimal_caps.json) include the least integer at each base width, both tests, the extra widths for sums and the split counts for their extensions.

| Rounds | Digits | Profiles | Integers |
|---:|---:|---:|---:|
| 4 | 155 | 14 | 156,294 |
| 4 | $161+6k$ | 82 | 12,229,409 |
| 5 | 153 | 12 | 129,795 |
| 5 | 155 | 62 | 689,662 |
| 5 | 159 | 671 | 563,931,002 |
| 5 | 161 | 560 | 1,971,218,802 |
| 5 | $163+6k$ | 185 | 2,066,874,878 |
| 5 | $165+6k$ | 3,228 | 61,560,700,902 |
| 5 | $167+6k$ | 1,190 | 18,592,039,410 |
| 6 | 162 | 136 | 2,359,638,620 |
| 6 | 163 | 2 | 10,080,000 |
| 6 | $168+6k$ | 544 | 200,235,408,080 |
| 6 | $169+6k$ | 24 | 3,322,600,704 |
| 7 | 161 | 17 | 27,964,452 |
| 7 | 167 | 210 | 203,107,974,342 |
| 7 | $173+6k$ | 419 | 6,912,068,093,241 |

A profile fixes the exterior sums, the middle sums and any center digit. The first table counts each profile once up to a rotation adding three pairs. The isolated widths in the second table use shortened versions of some of the same profiles.

## 3. Normalizing a moving depth

At a candidate cap $B$ truncate the comparison to depth $D_j$. This is a necessary test, possibly below 71 pairs.

```math
D_j=\lceil(w+3j-B)/2\rceil,\qquad m=w-2D_0=B-1+f,\qquad f\in\lbrace 0,1\rbrace.
```

The depth first advances by $1+f$ pairs, then by $2-f$ pairs, alternately. Even with $B=29$, the first cut satisfies $D_0\ge57$ since $w\ge142$. The actual depth of at least 71 forces the [exterior type](decimal-tracking.md). Truncation preserves the phase and leaves at most seven exceptional pairs on the nine-pair type. For that type it suffices to start at $d=71,72,73$. Adding three pairs and subtracting four from the phase modulo twelve preserves every middle operation. This rotation works in both directions down to the shortest cut used here.

For the [neutral type](decimal-neutral.md), even the common shallowest cut needs an initial gap of at least 19 at four rounds. This excludes it at cap 16. For five through seven rounds the first cut must be on the neutral loop, because it recurs in all comparisons. Its only departure can occur on the last watched pair. The search allows this departure when a new pair is added. It finds no neutral profile at any of these caps.

Each possible next cut supplies the one or two new sums. Work back through twelve additions using both possible incoming carries. Retain prefixes of five, seven, nine and eleven pairs for four through seven rounds respectively. There are always enough middle digits for these pairs. The [first implementation](../scripts/decimal_tracking.cpp) solves the column equations. The [second](../scripts/audit_decimal_caps.cpp) traverses a forward digit table in reverse and compares the entire sorted lists.

Fill the remaining middle sums and any single center. Run the additions from the beginning at the original cut $d$. In addition to these fixed sums, compare the next $D_j-D_0$ sums at round $j$. For four, five and six rounds this takes 974,428,889, 120,186,107,305 and 300,597,078,929 trials respectively. The two different exterior cuts occasionally possible at the same sums are [mutually exclusive](decimal-fixed.md) on an actual middle.

At seven rounds a separate search with cap 28 tested **5,940,574,255,043** completions after prefix filtering. None survived. Cap 29 required **41,729,026,068,917** trials. Only the nine-pair type with $m=29$ produced survivors. All 419 profiles passed the literal replay. The [partition counts](../results/decimal_seven.json) cover all twelve starting phases of the neutral type separately for each parity.

## 4. Excluding smaller gaps and counting the endpoints

For each surviving profile, let $v_j$ be the greatest additional number of matching pairs beyond $d$ in comparison $j$. Use sums for the first comparison even in the literal test. Any matched input sums there can be split exactly like the pairs in the first return without changing the first image. Use the actual digits at every subsequent comparison for that test. The best gap for the profile is

```math
\max_{0\le j<R}(m+3j-2v_j).
```

The value is exactly $B$ for every surviving sum profile and for each successful literal profile. Any smaller gap would also pass the truncation at $B$, so all smaller gaps are excluded at once.

Starting at the representative $d$, all widths $2d+m+6k$ work. For a shorter representative $71-h$ one needs $h>0$, $d+h\equiv71\pmod3$ and $h\le\min_j v_j$. These conditions are also sufficient. They force the first $h$ middle pairs in a literal start to copy their split from step twelve. Each remaining pair of sum $q$ contributes $\min(q+1,19-q)$ choices.

For sums, allow the outer pairs to split too, with $\min(q,19-q)$ choices at the very first pair to exclude a leading zero. After three rotations the phase is restored and nine regular pairs have been added. For each entry of `counts` with `factor` $F$ and `initial` $(a_0,a_1,a_2)$, its contribution at extension $k=3t+j$, $0\le j<3$, is $a_j F^t$. Add these contributions to obtain the total at that width.

## 5. Reproduction and proof scope

```sh
xmake -b decimal_tracking
xmake -b audit_decimal_caps
xmake -b cuda_fixed
python3 -I -B scripts/decimal_caps.py --cuda --keep build/caps
python3 -I -B scripts/decimal_caps.py --read build/caps --lean
python3 -I -B scripts/decimal_seven.py
python3 -I -B scripts/decimal_seven.py --lean
python3 -B -m unittest tests.test_decimal_caps tests.test_decimal_seven
```

Build `decimal_fixed` and omit `--cuda` for the [CPU path](../scripts/decimal_fixed.cpp). The [CUDA path](../scripts/cuda_fixed.cu) rechecks reported hits on the CPU. [Python](../scripts/decimal_caps.py) replays the actual integers. Each line of the [profile list](../results/decimal_caps.txt) gives the round count, normalized initial gap, cut index, middle code in the [fixed-depth format](decimal-fixed.md), then the two lists of additional depths for sums and digits. A rejected digit test can have a negative additional depth.

[Lean](../formal/DecimalCaps.lean) certifies attainment by a family at each stated literal width, including the three phase rotations and the isolated shorter lengths. The statements also exclude palindromes from the input through the last return. [Two checkers](../results/decimal_caps_lean.json) replay 3,840 declarations. Exhaustion of the search, the counts and the lower bounds use the numerical verifiers outside Lean.

The [seven-round construction](../formal/DecimalSeven.lean) starts three families at widths 161, 167 and 173 and adds 18 digits to each. Together they cover exactly $161+6k$. The [replay](../results/decimal_seven_lean.json) checked 3,352 declarations in both kernels. The default command replays the [seven-round profiles](../results/decimal_seven.txt) and counts. The much longer exhaustive search and independent prefix audit can be run separately.

```sh
python3 -I -B scripts/decimal_seven.py --cuda --keep build/seven
python3 -I -B scripts/decimal_seven.py --read build/seven --audit
```
