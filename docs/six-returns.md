# Six-step returns in exactly 16 bases through 100,001

**English** · [简体中文](six-returns.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** Let $T_b$ add an integer to its digit reversal. Which bases allow a fixed pattern of growing blocks to return after six additions? In bases 2 through 100,001 the following list is complete. Every positive case has a strict Lychrel witness.

| Digits gained in six steps | Bases |
|---:|---|
| 1 | 6022, 11908, 26083 |
| 2 | 4, 11, 17, 77, 668, 1172, 3921, 9213, 10113, 20189, 33473, 34742 |
| 3 | 4, 197 |

Base 4 occurs twice. The [17 digit lines](../results/six_examples.txt) and their [index](../results/six_examples.json) cover all 16 bases. For example, in base four the eight-digit input `10332300` returns after six steps with two added digits. [Lean](../formal/SixExamples.lean) proves every positive row with its explicit starting integer. The [statement](../formal/SixReturn.lean) requires a strict Lychrel number at every round, the six-step equality and the exact length at all rounds. [Both kernels](../results/six_examples_lean.json) checked the proofs. The exclusions combine mathematical reductions with a [finite search](../results/six_returns.json).

## 1. Scope and two sharp minima

Take fixed digit words $X_i$ and nonempty digit words $U_i$. Allow any positive number $m$ of blocks and any positive integer $h$. The numeral must be canonical and the following identity must hold for every sufficiently large $k$.

```math
W(k)=X_0 U_1^k X_1 \cdots U_m^k X_m,\qquad T_b^6 W(k)=W(k+h).
```

The exclusions allow palindromes, unbounded fixed widths and every choice of the growing blocks. Six need not be the least return time. There is no conclusion about orbits without this form of return.

For **one nonconstant growing word**, the shortest return in any base is **six additions**. The least base at that length is **197**. A [516-digit example](triple-197.md) works with a three-digit block. This block is also as short as possible.

Indeed the [endpoint bounds](universal-exterior-growth.md) force growth at most two in fewer than six steps for $b\ge5$. The [period-two collapse](periodic-bulk-dynamics.md) makes any repeated word of width two constant. [Bases three and four](word-exterior.md) have no return that short. In binary the last bit toggles, [two steps are impossible](word-returns.md), and the four cyclic schedules `0011`, `0101`, `0111`, `1111` cover four steps. Only `0101` has a reachable cycle. Its growth is two. At six steps the proof below leaves only base 197 for a nonconstant word up to 100,001.

## 2. The short list of cases

Restricting $k$ to an arithmetic progression lets us set $h=1$. Write $g$ for the sum of the resulting block widths. A growing step gains one digit, so $g$ counts the overflows. A fixed number of reverse-and-add steps preserves a periodic interior away from a bounded margin. Carry propagation settles in one period because a carry map is constant or the identity. Hence a deep exterior cut has a closed walk in the [column graph](paired-periods.md). Time may be rotated on the periodic part. The argument only needs the finite phases of a return.

* The [binary six-step exclusion](word-returns.md) covers all growths. For $b=3,4$ one has $g\le4$. For $b\ge5$ one has $g\le3$.
* For $g=1$ there is a single repeated digit. For $g=2$ the two-digit collapse leaves one constant run or two one-digit blocks. The [paired reduction](paired-short.md) either replaces their common digit by one growing run or forces complementary extreme digits. The one-run solver tests the schedules `000001`, `000011`, `000101` and `001001`. The latter three also cover every paired case.
* For $g=3$ and $b\ge9$, [equality in the growth bound](one-run-alternating-obstruction.md) forces the alternating schedule `010101`. For bases 3 through 8 the independent small graphs test all cyclic schedules at growth three and all growth-four schedules at bases 3 and 4. No nonstationary closed walk of the required width survives. At growth three a constant interior occurs in base 4. Neutral outer strips are addressed below.

For two complementary strips the [neutral search](../scripts/six_neutral.cpp) matches an exterior carry vector to a finite gap of either parity. If the exterior has not been exhausted after 1,900 cuts, test every remaining carry vector up to complement on the inside. Both actual orientations are tested on the outside. An unresolved inner search can be discarded only if its outer cut is impossible, and conversely. This gives exactly **4, 11, 17, 77, 668, 1172, 10113, 33473**. The other four growth-two bases repeat a three-step single-run return.

The exterior is computed twice, using interval and packed carry equations. The two traversals can visit different numbers of cuts before meeting. They give the same witnesses, including the gap parity and the distance to the center.

## 3. Can a third run grow between complementary strips?

Put $n=b-1$. With several blocks and $g=3$ each outer period divides one or two, so both strips are constant. Equal outer digits reduce to a single run for purposes of existence. Otherwise the outer digits are 0 and $n$. The remaining growing digit $d$ lies deep at the center. This includes the asymmetric split of widths one and two. The [flat-center bound](centre-split.md) excludes $d=0,n$ since every later phase would stay flat at the center once $k$ is sufficiently large.

The total inserted digit sum is $n+d$. Since reversal preserves value modulo $n$, the [digit-sum test](triple-spectrum.md) gives $n\mid63d$ and $r\mid d$, where $r=\gcd(63,n)$. Thus only multiples of $n/\gcd(r,n/r)$ strictly between 0 and $n$ need testing. In particular none is possible below base nine.

Follow the [interface construction](word-exterior.md) at depth $k+O(1)$. Align one overflow as a low shift L and the other two as high shifts H. The remaining six modes read `LOHOHO`. For input digit $d$ set $e=\lfloor2d/b\rfloor$ and $v=2d-ne$. In the flat strip the cut coordinates must be

```math
O=(-e,e),\qquad H=(v-e,e),\qquad L=(-e,e-v).
```

These follow by removing a low output digit at L or retaining one extra high digit at H. Search from the complementary cut to one of the constant targets with the [exact column equations](../scripts/paired_join.hpp). One L fixes its input sum uniquely, so the other five columns can be solved backwards using only bits. The finite-gap acceptance condition is never used here. The search covers 5,668 bases and 181,376 inner starting cuts. It exhausts 181,348 inner graphs. For all 28 remaining cuts a two-ended exterior search excludes both orientations. This rules out the extra case without requiring a bound on the separator lengths.

## 4. The three-digit block and the finite search

For a single nonconstant triple the [axis calculation](triple-spectrum.md) gives the exact candidates. At an aligned cut, the incoming low carry is sent by residue 2. The high outgoing carry is sent by residue $2j$ modulo three. On a growing step use the sum at $2j+1$ modulo three minus $b$ times its outgoing carry as the deferred offset. The [terminal generator](../scripts/six_interiors.hpp) checks the resulting cuts by ordinary column arithmetic. The numbers of constant and nonconstant targets are also checked from separate arithmetic formulas.

The [growth-three solver](../scripts/six_growth.cpp) covers all bases from 9 to 100,001. It may search from the outside or backwards from the targets. Group rotation and digit complement preserve the interior equations. The solver checks that the target set is invariant. The exterior root is expanded **before** taking the quotient. In the inverse direction it compares all rotated and complemented initial edges against each carry mask, preserving the simultaneous choices of the three carries. Full keys are compared on hash collisions.

Among 34,691 bases with at least one target, only 197 succeeds. After the first pass 358 cases need a larger search, then 87, then 15, then **zero**. For base 91925 the reverse search exhausts 1,023,998,483 representatives. [Actual base-197 paths](triple-197.md) reach nonconstant triples. A cutoff never counts as exhaustion.

## 5. Reproduce

The first three checks use only Python. The small native run goes through 1,000 and tests all branches. The last command runs the full exclusion, with about 20 GiB of free memory recommended for the largest graph. The Lean command needs the [proof toolchain](catalogue-lean.md).

```sh
python3 -B -I scripts/six_examples.py
python3 -B -I scripts/triple_spectrum.py
python3 -B -I scripts/six_returns.py
xmake build return_search
xmake build paired_short
xmake build word_exterior
xmake build six_neutral
xmake build six_growth
python3 -B -I scripts/six_returns.py --small
python3 -B -I scripts/six_examples.py --search --lean
python3 -B -I scripts/six_returns.py --search --cache build/six-returns
```
