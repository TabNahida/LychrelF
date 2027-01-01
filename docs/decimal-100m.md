# 196 at 100 million steps and a sharp 53-step test

**English** · [简体中文](decimal-100m.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** The 196 calculation and the 53-step construction use different starting integers. All the claims here concern finite times. Whether 196 ever reaches a palindrome remains open.

Starting from the full integer at 100 million, [two further calculations](decimal-chain.md) reach steps 120,461,599 and 150,000,000. A [full replay of the next 100 million additions](decimal-checkpoint.md) reaches step 200,000,000. The free middles in these extensions begin at the checkpoint.

## 1. What was checked for 196?

The [CUDA calculation using opposite sums](../scripts/cuda_pairs.cu) found no palindrome through 100,000,000 additions. The last number has **41,388,546 digits**. The longest matching ends in this interval have 43 digits each, attained at step 21,917,038. The [report](../results/decimal_far.json) includes hashes of the endpoint, growth bits and first mismatches at both 50 and 100 million steps.

**The full-digit check covers all 100 million steps.** The [second CUDA program](../scripts/cuda_orbit.cu) stores each decimal digit. Its [39 segments](../results/decimal_replay.json) start from 196 and then from the full preceding output. Thirteen segments cover the first 26 million additions. One segment bridges steps 26 to 50 million, followed by 25 segments of two million steps each. The [replay checker](../scripts/decimal_replay.py) counts common endpoints once and reconstructs the first mismatch and width change at every step. This yields a byte-for-byte match with the opposite-sum calculation, including the entire 41,388,546-digit endpoint. The [earlier CPU check](decimal-orbit.md) covers the first ten million additions.

Given the computed endpoint, its outer 512 opposite sums force 717 further steps without a palindrome. Keeping 65,536 pairs gives **92,776** further steps by the [carry argument](decimal-guard.md). Each step retains only digits fixed under both possible incoming carries. C++ and [Python](../scripts/decimal_far.py) agree. The number of direct parents of the next term that themselves have no parent has **13,361,471 digits**. The [ancestry calculation](decimal-ancestry.md) compared the full counts from C++ and Python.

**Extension through step 100,733,730.** A [two-stage check](decimal-guard.md) replays the first 100 million steps in 50 equal segments with a boundary record at every step. Retain 134,171 digits on either end, allow an arbitrary middle and check the remaining carry possibilities at each step. This guarantees a further **733,730** palindrome-free additions for 196 and a whole family of starts with a free middle.

## 2. Reading the step number from three sums

Let $q_j$ be the sum of opposite digits, starting from the outside at index zero. Use the following prefix of 16 sums.

`2, 1, 15, 4, 0, 11, 7, 10, 8, 17, 5, 6, 4, 3, 10, 8`

Fix the first $d$ entries, with $d\le16$. At each time read the first three sums. For $H\ge53$, do these observations agree exactly at times congruent modulo 53 throughout $0\le t\le H$, for every positive input satisfying the prefix? [Lean proves](../formal/DecimalPhase53.lean) that this holds exactly when $d\ge15$ and $H\le55$.

Each of the 788 branching proof steps considers both possible high carries and keeps a sufficient prefix for each successor. All 53 triples are distinct. With only 14 sums, `118205354933214922328454602701` fails at step 53. Even with 16 sums, `11820535493321544522328454602701` disagrees at steps 3 and 56.

[Python](../scripts/decimal_phase53.py) reconstructs all 53 triples and the 788 proof nodes from positional arithmetic, and checks both counterexamples by integer addition. [Lean and Nanoda](../results/decimal_phase53_lean.json) checked 4,793 declarations including dependencies. Both rejected an altered proof.

## 3. Long returns and central insertions

The [100,078-digit example](../results/decimal_50036.txt) replaces `000256` with `614128331657626856023930316` after 53 steps, preserving 50,036 digits on each side. This extends the [spacing criterion](decimal-53.md) to every depth from 21,145 through 50,036. The first and last 10,000 digits return at 4,255 consecutive multiples of 53. Round 4,256 preserves only 9,993 on the shorter side.

[Six thousand rounds](../results/decimal_53_long_rounds.json) were compared with the original input. The first round losing even the outermost sum is 5,314. The reference avoids palindromes through step 318,000. With the same 50,036 sums and any finite middle, the carry calculation guarantees no palindrome through step **269,054**. The second sum is odd, so the starting term is covered too.

A [99,236-digit example](../results/decimal_49618.txt) inserts just `347325672487426662275` between its equal-length halves after 53 steps. At step 106 only 49,609 pairs still agree on both sides.

Take each of the first 53 reference terms, keep the outer $d$ digits on either side for $1\le d\le50036$, and leave zero, one or two digits in the middle. Two central digits with the same sum produce the same first image. The [C++ search](../scripts/decimal_splices.cpp) widens the middle whenever the assumed exterior changes. The [CUDA check](../scripts/cuda_splices.cu) adds the full integers. Both produce the same [positive rows](../results/decimal_splices.txt).

| Middle digits | Classes | Equal sums | Equal digits |
|---:|---:|---:|---:|
| 0 | 2,651,908 | 130 | 121 |
| 1 | 26,519,080 | 821 | 760 |
| 2 | 50,386,252 | 1,568 | 1,464 |

After expanding the splits and removing duplicates, [8,654 distinct inputs](../results/decimal_splices.json) preserve the specified ends. None does so twice in succession. This census concerns only the stated family.

## 4. Reproduction

The first command checks the stored summaries. The full 196 run needs CUDA and substantial time. Lean and Nanoda independently replayed 2,963 declarations each for the [50,036-pair example](../results/decimal_53_long_lean.json) and the [central insertion](../results/decimal_insertion_lean.json). A [subsequent example](decimal-53-record.md) reaches 55,143 pairs.

```sh
python3 -I -B scripts/decimal_far.py
xmake -b cuda_pairs
xmake -b cuda_orbit
xmake -b decimal_ancestry
xmake -b decimal_guard
xmake -b audit_decimal_guard
xmake -b decimal_orbit
build/native/cuda_pairs 196 100000000 > orbit100.txt
python3 -I -B scripts/decimal_replay.py --engine cuda_orbit --reference orbit100.txt
python3 -I -B scripts/decimal_far.py --transcript orbit100.txt --ancestry
xmake -b decimal_splices
xmake -b cuda_splices
python3 -I -B scripts/decimal_splices.py --rebuild --cuda
python3 -I -B scripts/decimal_53_rounds.py --long --cuda
python3 -I -B scripts/decimal_phase53.py --lean
python3 -I -B scripts/decimal_53_long.py --lean
python3 -I -B scripts/decimal_insertion.py --lean
```
