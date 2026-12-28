# Five returns of the same neutral decimal ends

**English** · [简体中文](decimal-fifth.zh-CN.md) · [Topic index](topics.md)

Fix a depth $d\ge71$. Compare the first and last $d$ digits of the starting integer with the same positions after 12, 24, 36, 48 and 60 decimal reverse-and-add steps. In the neutral type, the **shortest possible initial middle has 25 digits**. At each such depth **329,455,106,538** integers attain this minimum. Allowing only the opposite sums to agree gives the same minimum.

This is the neutral case of the [twelve-step classification](decimal-tracking.md). For this case the minima for one through five rounds are **2, 7, 13, 19, 25**. See [earlier rounds](decimal-neutral.md) and the separate [nine-pair type](decimal-fixed.md). These finite returns do not imply an infinite nonpalindromic orbit.

## 1. Build one of the 167-digit examples

At depth 71, join the next five strings without the line breaks. The second line contains eighteen nines and the fourth contains eighteen zeros. The 25-digit middle is the third line. For any greater depth, extend the second and fourth lines by the same number of copies of their respective digits.

```text
10466830773031771866859505696065723178029667558041429
999999999999999999
9999499696873000807608237
000000000000000000
00331497656768209812175706075058585780880214770276650
```

This is phase 0 with pair sums `GCBH4FG6H687` and center 3. The [full list](../results/decimal_fifth.json) gives the frame and all **591** profiles. Each sum $s$ has $\min(s+1,19-s)$ digit splits, all giving the same first image. This row alone accounts for **142,248,960** starts. The phase is determined by the exterior. Within a phase the sums and center distinguish the profiles.

| Phase | 0 | 1 | 2–7 | 8 | 9 | 10 | 11 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Profiles | 38 | 98 | 0 | 24 | 47 | 128 | 256 |

The [neutral middle update](decimal-lifetime.md) remains valid for exactly 60, 61, 62 or 63 steps on 354, 166, 47 or 24 profiles respectively. This duration measures the persistence of a boundary condition. It is not a time to a palindrome.

## 2. Excluding all shorter middles

A neutral pair of sum nine can surround any valid middle without changing its lifetime. In the other direction, the last-pair exception in the exterior classification cannot persist for even 24 steps. Thus it suffices to exclude 23 and 24 digits, one length of each parity, and enumerate the solutions at 25.

For each phase and step the exterior prescribes a growth bit $e$ and a boundary bit $c$. With fixed-width reversal $R_m$ the update on a middle $X$ of width $m$ is

```math
0\le X'=X+R_m(X)+(10^e c-1)10^m+c<10^{m+e}.
```

The [block filter](../scripts/decimal_gate.cpp) reads only $k$ sums at first. It evaluates both decimal orientations of the block and tries both possible high carries. A 19-bit set tracks all possible sums one position deeper. This last pair may itself receive either high carry. Every genuine middle therefore follows an allowed path if its initial length is at least $2k+2$. Reject a prefix only if all paths fail. An [independent filter](../scripts/audit_decimal_gate.cpp) assembles the history one pair at a time. The two sorted prefix lists agree byte for byte at each depth.

| Pairs $k$ | Prefixes | Trials at 23 | Trials at 24 | Trials at 25 |
|---:|---:|---:|---:|---:|
| 8 | 3,037,812 | 208,363,525,080 | 395,890,697,652 | 3,958,906,976,520 |
| 9 | 15,499,358 | 55,952,682,380 | 106,310,096,522 | 1,063,100,965,220 |

For each prefix, test $19^{\lfloor m/2\rfloor-k}$ ways to fill the remaining pairs, with another factor of ten for an odd width. Both [CUDA](../scripts/cuda_fixed.cu) runs found zero hits at 23 and 24 and exactly the same 591 profiles at 25. They share the completion algorithm. The device packs each digit into four bits and tests five rounds before returning survivors. If a result queue fills, the host retries a smaller batch before recording any counts. It also replays the hits digit by digit. An [OpenMP version](../scripts/decimal_fixed.cpp) runs without a GPU.

## 3. Checks and reproduction

[Python](../scripts/decimal_fifth.py) reconstructs integers and checks all 35,460 additions. [Lean](../formal/DecimalFifth.lean) verifies the five returns and absence of palindromes through step 60 for every listed profile, including all permitted pair splits and extensions of the neutral ends. The [kernel replays](../results/decimal_fifth_lean.json) cover 3,331 declarations. Minimality and completeness use the finite searches.

The full search is substantial. To use the CPU, omit the CUDA build and `--cuda`. The unit tests use small prefixes and the saved results. Set `LYCHRELF_CUDA=1` for the optional device comparison at widths 25 through 30.

```sh
xmake -b decimal_gate
xmake -b audit_decimal_gate
xmake -b decimal_fixed
xmake -b cuda_fixed
python3 -I -B scripts/decimal_fifth.py --cuda --keep build/fifth
python3 -I -B scripts/decimal_fifth.py --read build/fifth --lean
python3 -B -m unittest tests.test_decimal_fifth
```
