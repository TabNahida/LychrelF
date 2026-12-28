# A 21,145-pair threshold for decimal end matches

**English** · [简体中文](decimal-depth.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** A 42,340-digit integer returns to its first and last **21,144 digits** after 34 reverse-and-add steps. Its middle grows from 52 to 66 digits. This is the longest possible match among all the waiting times through 47 that have a finite bound.

The [complete table through step 52](decimal-exterior.md) gives each spacing its own sharp bound and also covers overlapping digits.

## 1. The precise statement

Let $T$ denote ordinary decimal reverse-and-add, continued even after a palindrome. Write $q_j$ for the sum of the two digits at distance $j$ from opposite ends, starting at $j=0$. Use positive inputs of at least $2d$ digits. Fix $1\le p\le47$ and $d\ge21145$. The following are equivalent.

1. For some $x$, the first $d$ digits and the last $d$ digits of $x$ agree with those of $T^p(x)$.
2. Some $x$ satisfies $q_j(x)=q_j(T^p(x))$ for all $0\le j<d$.
3. At least one of $8,11,12$ divides $p$.

Thus the permitted values are **8, 11, 12, 16, 22, 24, 32, 33, 36, 40, 44**. Each gives arbitrarily long matches. Period 24 has two possible overflow patterns. The [previous threshold of 435](decimal-ends.md) still applies if we stop at 33 steps.

## 2. Why the threshold cannot be lowered

For the [explicit input](../results/decimal_21144.txt), the next pair changes from $(3,0)$ to $(9,9)$. Both comparisons therefore stop at exactly 21,144. The step-by-step length increments are

`0101010010101001010001010101001001`

[Lean](../formal/DecimalRecord.lean) proves the 34-step identity and equality of the two pairs of digit strings. [Both kernels](../results/decimal_record_lean.json) replayed the exported proof. [Python](../scripts/decimal_record.py) separately checks every addition, the first differing pair and absence of palindromes at times 0 through 34. The upper bound below uses a finite graph computation.

## 3. Proof of the classification

Equality of digits implies equality of sums. The [eight- and twelve-step constructions](decimal-ends.md) and the [eleven-step construction](end-recurrence.md) give digit matches of any prescribed depth at all positive multiples. The input may depend on the requested depth and time. They give no infinite decimal orbit certified to avoid palindromes.

For necessity, let $g$ be the number of steps gaining a digit. Closure of the outer three sums gives $2g\le p\le4g$ by the [endpoint bounds](universal-exterior-growth.md). A binary word records the gains in time order. At the first pair its sum $q$ goes to $2q$ or $2q+1$ at an ordinary step, and to $1+(q\bmod 10)$ at an overflow. Keep only words with a closed walk through admissible sums, up to rotation. The [independent count](../scripts/endpoint_counts.py) gives **113,398,943** such words in 299 period and growth pairs. The [previous computation](../results/decimal_ends.json) covers 285,297 through step 33.

At steps 34 through 47 we set aside just three words, up to rotation. In order of increasing period they are `0001` repeated nine times, `01` repeated twenty times and `00001110001` repeated four times. These have the three already constructed periods 36, 40 and 44.

For every other word, move one position inward at a time. Write $a,c$ for the outer offset and incoming low carry at a step, $A,C$ for the new ones, $e$ for its growth bit and $h,l$ for the two output digits. The [cut equations](paired-periods.md) are

```math
q+10a=10^e h+A,\qquad q+c=l+10C,\qquad q'=h+l .
```

Start with $a=c=0$ at the outer boundary. Require $C\in\lbrace 0,1\rbrace$, $-1\le A<10^e$, a nonzero first high digit, and the last sum in time equal to the first. The [forward](../scripts/decimal_depth.cpp) and [backward](../scripts/audit_decimal_depth.cpp) enumerations solve these equations in opposite orders within temporal segments. They retain multiplicities and use no interior symmetry reduction. A filter may reject a cut only if a further row is impossible even with some time constraints removed. A genuine depth $D$ therefore keeps at least its first $D-1$ rows. The two filters need not have the same cost.

Across these [147 additional cases](../results/decimal_depth.json), the two searches visit 12,239,965,601 and 9,607,351,084 path prefixes. Outside $(p,g)=(34,14)$ the largest retained depth is 2,785. In that remaining case both start from 36,365 outer rows. At depth 21,144 the programs remove the filter, normalize the time origin and agree on the same **127 distinct cuts**. The [Python check](../scripts/decimal_depth.py) carries all 19 possible starting sums through each cut, preserving the starting sum as a label. None can close one further row. This also rules out a match of 21,145 *sums*.

## 4. Reproduce the result

The first two commands check the saved computation and concrete arithmetic. The third replays the proof with the [Lean tools](verified/README.md). The final command repeats the new part of the search. A work limit stops the run without deciding the case.

```sh
python3 -B -I scripts/decimal_record.py
python3 -B -I scripts/decimal_depth.py
python3 -B -I scripts/decimal_record.py --lean
xmake -b decimal_depth
xmake -b audit_decimal_depth
xmake -b decimal_depth_wide
xmake -b audit_decimal_depth_wide
python3 -B -I scripts/decimal_depth.py --search --threads 6 --cache build/decimal-depth
```
