# A palindrome inside a 51-step decimal end match

**English** · [简体中文](decimal-51.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** At 51 decimal additions a number can pass through a palindrome and recover its first and last **28 digits**. Every starting width from **67** works. Requiring a 29th pair to return rules out every palindrome in the interval for all spacings through 60. The same cutoff holds for matches of sums.

The [62-step classification](decimal-four.md) extends the 29-pair cutoff through step 61. Through step 64 the sharp cutoff rises to 38 pairs.

## 1. The sharp test

Continue decimal reverse-and-add $T$ even at palindromes. For each $j$ starting at zero let $q_j$ be the sum of the digits at distance $j$ from the two ends. Compare a positive $x$ of at least $d$ digits with its image after $p$ additions. Overlap is allowed.

```math
1\le p\le60,\qquad q_j(x)=q_j(T^p(x))\qquad(0\le j<d).
```

* For $d\ge29$, every term from time zero through $p$ has an odd sum among its first 29 pairs.

* For $d=28$, a palindrome anywhere in that interval requires $p=51$. In particular the [earlier 28-pair test](decimal-palindrome.md) extends from step 47 through step **50**. At 27 pairs the [40-step examples](decimal-spacing.md) still apply.

* For $p=51$ and $d=28$, the possible input lengths with a palindrome are exactly $n\ge67$. One can put a palindrome at step 12 for every such length except 68. At 68 digits step 34 is compulsory. These statements also hold when each end must return digit for digit.

The test includes both endpoints. Every length in the construction has a palindrome **strictly inside** the interval. It gives no guarantee beyond step $p$ and makes no assumption about the orbit of 196.

## 2. The smallest example with matching digits

Here are the starting integer, the palindrome at step 14 and the return at step 51. The lengths are 67, 71 and 85.

```text
1044891689509614744002925699000007124202997520300436525914886209340
13774798576444669506867777403432476667423430477776860596644467589747731
1044891689509614744002925699314666674829673377027476667502997520300436525914886209340
```

If only sums must match, the least starting value is the following. Its palindrome occurs at step 34.

`1000204400000200002320110000003204599749262996999647999235799899650`

At the minimum width the [complete count](../results/decimal_51.json) separates by palindrome time. A profile specifies all 33 input pair sums and the center digit. The digit column fixes both outside words. The sum column allows their digits to vary as well.

| Step | Profiles | Matching digits | Matching sums |
|---:|---:|---:|---:|
| 12 | 87 | 407,276 | 454,103,346,693,726,535,680,000 |
| 13 | 53 | 103,474 | 4,635,446,926,457,733,120,000 |
| 14 | 24 | 35,844 | 6,166,064,566,815,739,084,800,000 |
| 34 | 1 | 13,440 | 302,103,446,871,418,601,472,000,000 |
| **Total** | **165** | **560,034** | **308,728,250,231,854,524,825,600,000** |

They produce 165 distinct first images, five distinct palindromes and eleven distinct final values. At 68 digits just two profiles survive. They give **14,080** digit matches and **316,489,325,293,867,106,304,000,000** sum matches. Both profiles go through the same palindrome.

## 3. Constructing every width

The [finite list](../results/decimal_51_widths.txt) supplies an input and a palindrome time for each length from 67 to 151. For a longer length $n$, use the first 67-digit input $a$ in that list, set $k=n-67$ and take

```math
x=(10^k+1)a,\qquad
T^i(x)=(10^k+1)T^i(a)\quad(0\le i\le51).
```

All the reference values have at most 85 digits. Since $k\ge85$, the two copies never overlap. Reversing the whole word gives two copies of the fixed-width reversal, so addition gives the identity by induction. At step 12 both copies and the intervening zeros form a palindrome. At step 51 the outside 28 digits on each side return.

[Lean checks the two-copy construction](../formal/DecimalReturn51.lean) and the [all-widths theorem](../formal/DecimalReturn51Table.lean). The [export](../results/decimal_51_lean.json) passes both kernels. This proves existence, including an interior palindrome. The upper bound, minimum length, time restrictions and counts use the following finite computations.

## 4. Locating the palindrome

Use the [column equations](decimal-exterior.md) with the [overlapping and zero-padded interpretation](decimal-palindrome.md). The previous proof covers steps 1 to 47. For each spacing from 48 to 60, the [CUDA enumerator](../scripts/cuda_even.cu) tries every cycle of the outermost sum up to rotation. It finishes the last 17 positions of each partial cycle on the GPU. The independent rotation count uses Burnside's lemma. No growth patterns are omitted.

Mark each phase where **all** sums read so far have been even. A palindrome can occur only at a marked phase. Remove a path with no marks. At every retained cut require a possible next row with no condition on its first and last sums. This is necessary through depth 27 for any match of 28 or more pairs. Forward and inverse walks give identical layer counts and [terminal cuts with marks](../results/decimal_51.txt). Each run counts **32,167,422,642** outer cycles and **33,044,807,435** retained paths over all layers.

Only five spacings reach that frontier. In the next table the first column of counts is the frontier size. Each later column counts a cut and a time origin with an even mark and room for at least one more open row after the indicated number of closed rows.

| Steps | At depth 27 | After 28 | After 29 |
|---:|---:|---:|---:|
| 51 | 1,456 | 6,433 | 0 |
| 56 | 2 | 0 | 0 |
| 57 | 14 | 0 | 0 |
| 59 | 271 | 4,241 | 84 |
| 60 | 164 | 531 | 0 |

At depth 29, none of the 84 cases allows a second open row, even with no palindrome constraints. The [Python check](../scripts/decimal_sightings.py) recovers the sum of each additional closed row directly from the two adjacent cuts. At a step its next sum is an affine function of the present sum with slope $1+10^{-e}$, where $e$ is the growth bit. The product of these slopes exceeds one. Thus the closed starting sum is unique. All calculations use integers.

At depth 28, try four further open rows. A mark at zero needs an even input sum. A mark at positive time needs equal high and low digits entering it. Test time $p$ separately. Only **112** choices of cut, origin and mark remain. All have $p=51$. Rotating the growth bits to start at the palindrome gives just one word.

`000111000100001110001000011100010001100011000100010`

## 5. From a cut to an integer

A [separate C++ enumeration](../scripts/decimal_marked.cpp) fixes this time origin. It records half the pair sums at the marked phase and checks the incoming digit pairs. The 112 cases reduce to 46 marked cuts. Each has just one path to it in that orientation. The palindrome fixes both ends at the mark, so the cuts determine the two end strings at every later phase, including the return. For a sum match the original splits are still free.

If the starting width is below 56, a suffix of the 28 sums has to be symmetric and any central sum must be even. This leaves 66 cases with 18 distinct combinations of a representative input and a mark. A balanced split of each sum gives a representative. All other splits have the same first image. None of these cases works.

For widths 56 to 68, fill the remaining 0 to 12 digits. Each pair contributes 19 possible sums. A central digit has ten choices. At a time-zero mark each input pair must be equal, giving ten choices per pair. For each cut, [CPU enumeration](../scripts/decimal_middle.cpp) and an independent [packed-decimal CUDA check](../scripts/cuda_middle.cu) agree on the number of hits and the least index for each width. Together the cases cover **8,121,298,192** assignments per implementation. The first solutions have an 11-digit middle. The [saved profiles](../results/decimal_51.json) are rechecked by direct reverse-and-add. The count multiplies the numbers of digit splits of each pair, excluding a leading zero.

## 6. Reproduction

Use the first two commands to replay the saved data and [Lean exports](verified/README.md). The third prints an example. The CPU commands repeat the marked trace and middle enumeration. The last three commands also redo the CUDA frontiers in both directions and compare the independent middle results.

```sh
python3 -B -I scripts/decimal_sightings.py
python3 -B -I scripts/decimal_sightings.py --lean
python3 -B -I scripts/decimal_sightings.py --width 196
xmake -b decimal_marked
xmake -b decimal_middle
python3 -B -I scripts/decimal_sightings.py --native
xmake -b cuda_even
xmake -b cuda_middle
python3 -B -I scripts/decimal_sightings.py --search --cache build/decimal-sightings
```
