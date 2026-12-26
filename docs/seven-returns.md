# No growing-word return through 42 steps in base seven

**English** · [简体中文](seven-returns.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** A base-seven construction with any fixed number of repeated words, between arbitrary fixed separators, needs at least **43** additions to return. This doubles the range of the [earlier exclusion](word-exterior.md). The lower bound allows palindromes. It leaves other forms of infinite avoidance open.

More precisely, write $T$ for ordinary base-seven reverse-and-add. Let $m,h$ be positive integers, $X_i$ fixed words and $U_i$ fixed nonempty words. There is no canonical numeral of the form below satisfying the equation at all sufficiently large integer parameters with $1\le p\le42$.

```math
W(k)=X_0 U_1^k X_1\cdots U_m^k X_m,\qquad
T^p W(k)=W(k+h).
```

The distinction is important. At two and three steps one can already [repeat both ends](end-recurrence.md) for any prescribed finite number of rounds. In those examples part of the original numeral is spent on each round. Here **every** variable block must grow.

## 1. Checking the outside

Take one progression of parameters with difference $h$ and absorb $h$ copies into each word. We can now take $h=1$. There are $g=\sum_i |U_i|$ overflows per round. Choose one schedule occurring for arbitrarily large parameters. The [exterior argument](word-exterior.md) excludes one and two additions and gives $2g\le p\le3g$. [Strict alternation](alternating-strips.md) has already been excluded at every period.

Between successive overflows, include the second overflow in the segment. Its length is at most four. On the outside pair, an ordinary step at sum $q$ gives $2q$ or $2q+1$ and an overflow gives $1+(q\bmod7)$. The carry must make the specified choice possible. The sum just after an overflow is in $1,\ldots,7$. For each length the possible predecessors give a partial function on these seven sums.

[C++](../scripts/seven_exterior.cpp) enumerates segment-length words once per cyclic rotation class. [Python](../scripts/seven_exterior.py) counts the same classes using Burnside's lemma. For a rotation whose fixed words are $j$ repetitions, group the shorter words by length and composite predecessor map $R$. The repetition is admissible exactly when $R^j$ has a fixed point among the seven sums. Weight by $\varphi(j)$ and divide by $g$. Both counts agree in each of 167 cells. Together they give **8,749,672** schedules, including 20 alternating ones.

### Which cycles matter

Deep in the first growing blocks each phase is periodic after a bounded margin. The carry across a whole period either fixes a bit or is the identity. A single growing word has width $g$. Otherwise let $a,z$ be the widths of the outermost growing words. The radial graph must contain a reachable closed walk of length dividing one of

```math
g,\qquad \mathrm{lcm}(a,z)\quad(a\ge1,\ z\ge1,\ a+z\le g).
```

On interior cuts, simultaneous digit complementation and temporal rotations preserving the schedule are graph symmetries. During depth-first search the active path is stored exactly. Only fully explored vertices can be reused, with full-key equality. A projection of any closed walk crosses a back edge. From each reached head the program tests closed walks **without** identifying symmetric labels, including walks that revisit vertices. Every eligible walk repeats a single edge, with a unique digit label.

A work limit triggers another computation. Three deferred schedules used the same traversal with a larger budget. For nine others the program expanded raw layers to exhaustion without merging any states. These nine tests processed 42,632,092,349 path prefixes. The longest took 12,098 layers. [The report](../results/seven_exterior.json) contains **31 neutral classes**, including the 14 classes previously checked through 21. No unfinished job is counted as a rejection.

## 2. Crossing the separators

In a neutral strip the two digits are 0 and 6 in opposite order. Up to simultaneous time rotation and carry complementation the 17 new cases are below. A 1 in the first word marks an overflow. A 1 in the second means that phase outputs 6 on the high side. The last column is the number of copies of the **whole row**.

| Overflow | Carry | Copies |
|---|---|---|
| `001` | `100` | 8–14 |
| `001` | `110` | 8, 10, 12, 14 |
| `001001001` | `100110110` | 3, 4 |
| `001001001001001` | `110110100110110` | 2 |
| `001001001001001001001001001` | `100101010100111001011000110` | 1 |
| `000100101011` | `110100100110` | 2, 3 |

Apply the [separator induction](word-exterior.md#3-why-a-finite-separator-cannot-start-a-different-pattern) successively at integer slopes $1\le j<\lfloor g/2\rfloor$. Number overflows from zero. Select the $j$ indices $\lfloor ig/j\rfloor$ for $0\le i<j$ as low shifts L, leaving the other overflows as high shifts H. This distributes the shifts across time. Only the total $j$ matters for aligning the separator at depth $jk+O(1)$ in the two words.

Remove the unique self-loop at the initial cut and unfold every departure. At slope one the direct tree and a literal Python enumeration count 12,653 vertices over 17 tests. For the other 56 tests a child is retained exactly when it admits a further complete row. The two programs independently count 299,065,242 retained vertices. The maximum departure depth is 111 before restoring any discarded leaf. Thus a separator cannot change the periodic stream for an unbounded distance.

## 3. The last interval

**Odd growth.** For $g=2s+1$ the induction forces complementary strips to depth $sk-O(1)$. The midpoint lies deep inside one growing word because all boundaries have integer slopes. If this word has width greater than one it overlaps a forced strip by an unbounded amount and so is constant. Otherwise it already has width one. Write $d$ for its digit. Every growing digit outside the remaining unit interval contributes 0 or 6 to the digit sum. Hence the sum $D$ of all inserted digits satisfies $D\equiv d\pmod6$.

Let $E$ be the digit sum at one sufficiently large parameter. Each addition doubles the value modulo 6. Compare two consecutive returns.

```math
D\equiv(2^p-1)E,\qquad (2^p-1)D\equiv0,\qquad D^2\equiv0\pmod6.
```

Since 6 is squarefree, $d=0$ or $6$. A long constant middle stays flat near the midpoint for the next fixed $p$ additions. Starting sufficiently late in the family and repeating the return would give a permanently flat center at an extreme digit. This contradicts the [center bound](centre-split.md) with zero initial delay. No search in the last half interval is required.

**Even growth.** For $g=2s$ only a bounded middle remains. The [center equations](temporal-center.md) test closure for every finite width and both starting parities. For nine classes the two implementations agree on 976,312 vertices in total. For `001` with carry `110`, rotating by three exchanges parities. Every group has form `LOOHOO` and has $2^{16}$ possible labels. The two smallest sizes are checked by both methods.

The [inverse calculation](../scripts/seven_gaps.cpp) discards transitions to labels that can neither finish nor move for any next demand. It identifies rotations only at the first departure. The [forward audit](../scripts/audit_seven_gaps.cpp) uses neither simplification. In the 36-step case it visits **6,972,564,300** nodes, reaching depth 681. Neither calculation finds a terminal middle. This finishes the exclusion.

## 4. Reproduction

The [outside report](../results/seven_exterior.json) and [middle report](../results/seven_gaps.json) record finite computations. The exclusions have not been formalized in Lean. The [positive end matches](seven-matches.md) have separate Lean proofs.

```sh
python3 -B -I scripts/seven_exterior.py
python3 -B -I scripts/seven_gaps.py
xmake build seven_exterior
xmake build audit_seven_ends
xmake build decimal_layers
xmake build seven_gaps
xmake build audit_seven_gaps
python3 -B -I scripts/seven_exterior.py --search --threads 8 --cache build/seven
python3 -B -I scripts/seven_gaps.py --search --python-centers --threads 8 --cache build/seven
```
