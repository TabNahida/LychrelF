# Five obstructions at every multiple of a joint pattern

**English** · [简体中文](neutral-windows.zh-CN.md) · [Topic index](topics.md)

## 1. What can be excluded

**★ Tab Ye · LychrelF.** A return may grow any number of repeated
words, each separated by an arbitrary fixed word. Use the
[general return equation](word-returns.md), with $T_b$ denoting
reverse-and-add in base $b$. By restricting the parameter to a
progression we can absorb any positive increment into the words.

```math
W(k)=X_0 U_1^k X_1\cdots U_m^k X_m,\qquad
T_b^p W(k)=W(k+1),\qquad g=\sum_{i=1}^m |U_i|.
```

Suppose that in a long strip near the outside, after a bounded
prefix, the [cut in each addition](paired-periods.md) is neutral.
Write $o_i$ for the overflow bit and $c_i$ for the carry bit in
this strip. The high and low **output** digits there are
$(b-1)c_i$ and $(b-1)(1-c_i)$ respectively.

**Theorem with finite computations.** There is no such return if
$(o,c)$ is any positive number of copies of any row below. Allow
simultaneous time rotation, complementing all carry bits, and
palindromes. Each word shown is in time order. The final columns
give the lookahead and number of surviving first-layer labels.

| $b$ | $o$ | $c$ | Depth | Labels |
|---:|---|---|---:|---:|
| 7 | `001001` | `100100` | 4 | 7 |
| 7 | `001001001001001001` | `100110110100110110` | 4 | 21 |
| 10 | `00001110001` | `00111010011` | 6 | 13 |
| 10 | `000100010001000100010001` | `010100101011010100101011` | 6 | 27 |
| 14 | `0010100101` | `0001011101` | 14 | 12 |

Each row restricts the **pair** of patterns. A different carry
sequence with the same overflows requires a separate argument.
The [center obstruction](temporal-center.md) already handles two
equal growing runs. The new issue is whether intervening words
can break the runs before reaching the center.

## 2. Passing an interface

The outside strip extends to depth $k-O(1)$ whenever it is the
settled periodic part of the two outermost growing words.
Suppose it has been forced to depth $jk-O(1)$ with $0<2j<g$.
Remove $jk-C+f_i$ pairs in phase $i$, for a sufficiently large
constant $C$. Number the overflows from zero. Select the first
$j$ even-numbered overflows and let $f_i$ count selections before
phase $i$. Then $f_0=0$ and $f_p=j$. The last cut is now at the
same relative depth in $W(k+1)$ as the first cut in $W(k)$.

A growing block spanning the cut is already constant, since a
whole copy occurs in the forced portion. Fixed separators at
this slope have shifted by exactly $j$. Therefore the two end
comparisons again agree up to a bounded margin before the next
slope or the center. This is the
[change of alignment](alternating-strips.md) with constant digits.

For ordinary steps use O. For overflows use H or, at a selected
step, L. Their shifts $(u,d)$ are $(0,0),(1,0),(0,1)$ respectively.
The starting coefficients and the rule for input sum $q$, output
pair $(y,x)$ and next coefficients $(A,B)$ are

```math
\alpha=b^u c_i-1,\qquad \beta=1-b^d(1-c_i),\qquad
A=q+b\alpha-b^u y,\qquad bB=q+\beta-b^d x.
```

## 3. Checking all windings at once

Make a graph on the phases of one row. Each ordinary step has
one O edge. Each overflow has H, with an optional L at every
even-numbered overflow. The number of overflows in the row is
even. Thus every selected schedule above, at any multiple, is
a closed walk. Extra walks are harmless.

Extend each edge by one radial layer using the displayed rule.
Adjoin $q$ to the source vertex and $x+y$ to its destination.
Keep only edges in directed cycles. Repeat to the indicated depth,
retaining the first edge, its input and output sums, its digits
and its new cut. For **each initial edge** the only surviving
label has $q=x+y=b-1$, the prescribed digits, and
$(A,B)=(\alpha,\beta)$. In particular the same proof applies
one layer deeper. Complementation preserves this test, by the
coefficient symmetry in the center proof.

Continue across every interface strictly before the center.
Only a bounded middle can differ from the two constant strips.
The two initial width parities are now excluded by the
[all-windings invariants](../results/temporal_center.json).
This proves the theorem without a bound on the number or length
of the fixed separators.

## 4. Reproduction

The [C++ graph search](../scripts/alternating_strips.cpp) and
[Python carry calculation](../scripts/neutral_windows.py) compare
every projection. The [window report](../results/neutral_windows.json)
links each case to both center checks by graph digest.

```sh
xmake build alternating_strips
xmake build temporal_center
python3 -B scripts/verify_temporal_center.py --bin-dir build/native
python3 -B scripts/neutral_windows.py --bin-dir build/native
```
