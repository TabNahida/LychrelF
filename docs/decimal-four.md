# Four decimal end matches share one palindrome

**English** · [简体中文](decimal-four.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** Compare a decimal integer with its image 62 additions later. From **100 digits** onwards, the first and last **37 digits** can agree in four consecutive comparisons. One palindrome lies inside all four intervals. The fifth comparison must fail. Through step **64**, matching 38 opposite sums rules out every palindrome between the two observations.

## 1. The sharp test

Let $T$ add the decimal reversal, even at a palindrome. Write $x_i=T^i(x)$ for a positive initial integer $x$ of $n$ digits. Let $q_j$ be the sum at distance $j$ from the two ends, starting at zero. For $d\le n$ compare the following sums, allowing the ends to overlap.

```math
1\le p\le64,\qquad q_j(x_0)=q_j(x_p)\qquad(0\le j<d).
```

* For $d\ge38$, **each** term at times $0,\ldots,p$ has an odd sum among the first 38 pairs. None is a palindrome.
* For $d=37$, a palindrome at any of these times forces $p=62$. It is unique in this interval. The lengths and times below are exact for either sum matches or digit matches.
* Thus the [previous sharp cutoff](decimal-51.md) of 29 pairs extends through **61** steps. At 62, 63 and 64 the cutoff is **38** when all spacings up to the stated limit are included.

| Initial digits $n$ | Possible palindrome times |
|---|---|
| Below 99 | None |
| 99 | 52 |
| 100 | 53, 54, 55 |
| 101 or more | 52, 53, 54, 55 |

## 2. Why four consecutive comparisons work

Use this 100-digit example. A direct check needs only ordinary addition and reversal.

```text
1282862361255955059950430955928160886020000000076059999516078963788060839548045049059569453162268282
```

Its palindrome occurs at step 55. Compare $x_i$ and $x_{i+62}$ for $i=0,1,2,3$. Both ends agree for 37 digits and the later number is always 22 digits longer. At $i=4$ the last 37 and first 36 digits still agree, but the earlier number has a **larger 37th digit from the left by exactly one**. Hence even the sums stop matching.

```python
x = int("1282862361255955059950430955928160886020000000076059999516078963788060839548045049059569453162268282")
a = [str(x)]
for _ in range(66):
    a.append(str(int(a[-1]) + int(a[-1][::-1])))
assert [i for i, s in enumerate(a) if s == s[::-1]] == [55]
for i in range(5):
    u, v = a[i], a[i+62]
    assert len(v) == len(u) + 22
    assert u[:36] == v[:36] and u[-37:] == v[-37:]
    assert int(u[36]) - int(v[36]) == (i == 4)
```

This behavior is forced. For a palindrome at time $j$ in the table, the comparison at the next $j-52$ starting times succeeds **digit for digit**, even if the initial match was only in sums. The next comparison loses exactly the digit above. With $j=55$, the first three growth bits are `001`, so the first four widths are $n,n,n,n+1$.

## 3. The two shortest lengths

The least integer giving a 37-digit match with a palindrome is

```text
142460598091005693566334555513460768406300000045074992902219990496715430665532475439650129089495434
```

| Digits | Palindrome step | Middle profiles | Starts with matching digits |
|---:|---:|---:|---:|
| 99 | 52 | 184 | 136,135,300,860 |
| 100 | 53 | 336 | 399,086,134,920 |
| 100 | 54 | 208 | 68,864,334,610 |
| 100 | 55 | 138 | 949,615,568,406 |

There are **1,417,566,037,936** such 100-digit starts. For the weaker test of sums the exact totals at 99 and 100 digits are, in that order,

```text
26858412166977042969071777218560000000000
313932753363905238837850262352691200000000
```

A profile specifies the middle sums and the central digit when present. Each sum $q$ contributes $\min(q+1,19-q)$ choices of digits. For a sum match include the outer 37 factors and exclude a leading zero. The first addition forgets how the pairs were split. At 99 digits all starts yield 184 distinct first images, then 84 second images and **one common third image**. At 100 digits there are just two different palindromes. See [all profiles and minima](../results/decimal_62.json).

## 4. Reducing the search to four cases

For steps 1 to 60 use the [previous result](decimal-51.md). For each longer spacing below, the [CUDA search](../scripts/cuda_even.cu) first tests closed walks of the outermost sum up to rotation. A mark is a time when every sum seen so far is even. Keep only paths with a mark and a possible extra inward row with no time closure. This extra row is necessary even across the middle, using the [zero-padded column equations](decimal-palindrome.md). Forward and inverse passes must give the same layer counts and the same [cuts and marks](../results/decimal_62.txt).

| Spacing | First rows | Paths at depth 27 | Growth schedules starting at a mark |
|---:|---:|---:|---:|
| 61 | 17,699,254,108 | 0 | 0 |
| 62 | 27,425,865,054 | 2,629 | 1 |
| 63 | 42,508,729,946 | 267 | 2 |
| 64 | 65,903,106,818 | 19,352 | 4 |

[C++](../scripts/decimal_marked.cpp) starts over from each of these seven schedules, placing the mark at phase zero. Until the final matched row, the next matched row is closed, so it must also exist at this time origin. At the last row we try **all** origins for the open continuation. The schedules of lengths 63 and 64 do not reach 37 pairs. At length 62, depth 38 gives 38,072 paths. Across all rotations just 82 pass the one-row test and none pass two rows. Even a phase with all 38 sums even has now been excluded.

At depth 37 there are 658,154 paths. After one and two open rows the respective numbers of viable rotations are 29,474 and 1,346, the latter from 324 paths. For a palindrome at a positive time, the incoming digits must agree on both sides of every pair. At time zero test only parity. Test step 62 separately. Enforcing these conditions on the closed rows and two open rows leaves **244** cases.

The [prefix search](../scripts/decimal_prefix.cpp) adds five open rows and tests three more simultaneously using subsets of $19^3$ possible triples. Only **four** cases survive, with 54 five-sum prefixes. Extending to eight rows with the same three-row test gives 1,264 prefixes. The reverse pass also reads the last three rows, giving 273,842 eleven-sum prefixes. We compare the projections in both passes. The four cases have distinct rotations of one growth word, so the actual growth fixes the palindrome time uniquely. Every palindrome starts with the same 37 digits.

```text
1771014489310167588324310463564431004
```

## 5. Where the fourth comparison breaks

The carry into the high digit at distance 36 comes from the next sum different from nine, read inwards. A value below nine forces zero, one above nine forces one. At time 62 the first such value is already within the eight extra rows. Both passes give the following possibilities. Here $e$ is the width gain and $a$ is the high offset after 37 pairs on the first addition, in the [cut convention](decimal-exterior.md).

| Palindrome step | $q_{36}(x_0)$ | $(e,a)$ | First non-nine at time 62 |
|---:|---:|---:|---:|
| 55 | 9 | $(0,0)$ | 4 |
| 54 | 9 | $(0,-1)$ | 10 or 18 |
| 53 | 0 | $(1,0)$ | 0 or 1 |
| 52 | 4 | $(0,-1)$ | 0 or 1 |

The low 37 output digits always agree because the outer sums agree. For $e=0$ the entering carry at time zero is $-a$. It agrees with the carry at time 62 in the first two rows. In the last row the two carries are one and zero. Adding them to four gives five and four, so the discrepancy stops there. In the third row $q_{36}=0$ forces zero carry out of that column in both additions. The width grows in both, shifting that column out of the observed high block. Apply the test again after each successful shift. The common palindrome is then one step closer to the new starting point.

## 6. All widths

At widths 37 to 73 an overlapping solution requires a symmetric suffix of the 37 sums with an even central sum if the suffix has odd length. Only two cases pass this test, and both fail direct calculation. For $74\le n\le100$ set $w=n-74$ and fix the first $\min(11,\lfloor w/2\rfloor)$ internal sums using Section 4. For each remaining pair try every sum from 0 to 18 and for an odd center try every digit. The [CPU column solver](../scripts/decimal_center.cpp) and [packed decimal CUDA solver](../scripts/cuda_middle.cu) agree on all 866 hits from **159,588,501** trials each. Section 3 counts those hits. The [Python replay](../scripts/decimal_four.py) checks their actual orbits.

For existence use the [finite list of starting integers](../results/decimal_62_widths.txt) for 99 to 222 digits. Except at 99 each has a palindrome at step 55. For larger $n$ use two copies of the 100-digit example with $n-200$ zeros between. At step $i$ each copy has width $100+g_i$, where $g_i$ counts the gains up to that step. The zero gap has length $n-200-g_i$. It is positive before each of the 65 additions, so each acts on the two copies independently. After addition 65 the gap may be zero. Shifting the time origin by 0, 1, 2 or 3 gives the remaining cases in Section 1.

[Lean](../formal/DecimalReturn62.lean) proves the 99-digit witness, the copy construction and the changes of time origin. The [interval proof](../formal/DecimalReturn62Table.lean) covers every required length. Both [proof checkers](../results/decimal_62_lean.json) accepted these results. The exclusions, exact counts and the necessity of the four-case classification use the separate finite searches.

## 7. Reproduction

The first command replays the saved data. The second prints a 196-digit example with the palindrome at step 54. Use `--lean` for the proof replay, `--native` for the CPU searches and `--search` for both CUDA directions plus the CPU checks.

```sh
python3 -I -B scripts/decimal_four.py
python3 -I -B scripts/decimal_four.py --example 196 54
python3 -I -B scripts/decimal_four.py --lean
python3 -B -m unittest tests.test_decimal_four
xmake -b decimal_marked
xmake -b decimal_prefix
xmake -b decimal_center
python3 -I -B scripts/decimal_four.py --native
xmake -b cuda_even
xmake -b cuda_middle
python3 -I -B scripts/decimal_four.py --search --cache build/decimal-four
```
