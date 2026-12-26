# Independent review of padding and the longer-return center conditions

**English** · [简体中文](long-core-return-audit.zh-CN.md) · [Topic index](topics.md)

This review checks [the longer-core proof](long-core-returns.md) and
[`scripts/long_core_return_automaton.py`](../scripts/long_core_return_automaton.py).
No mathematical defect was found in the padding equivalence, normalized
cycle reduction, or central triangle construction. The bounds below are
re-derived to make the indexing review inspectable.

## 1. Padding preserves both validity and the image

For a width-$`L`$ core $W$, let $z$ be the first central value of its core
map. The exact identity $z_E=bz+b-1$ shows equivalence of the lower
bound: if $z\le-1$, then $z_E\le-1$; if $z\ge0$, then $z_E\ge0$.
The universal upper bound $z\le b^{L+1}-2$ follows from the input digit
bounds, including a core with leading zeros.

The padded central value has the full width-$`(L+3)`$ representation
$0Z(b-1)$, retaining its initial zero. Its reversal therefore gives

```math
F(E(W))=(b-1)b^{L+2}+bF(W).
```

This fits the required width $L+3$ exactly when $`F(W)<b^{L+1}`$.
Thus the partial maps have the same validity domain; this is stronger
than an identity only when both sides happen to exist. It also holds
for width zero under the implementation's explicit empty-core convention.

Each core-map application adds one to the stated width and each
normalization removes two. Consequently a normalized cycle satisfies
$m=2g$. The validity equivalence permits every removed padding pair to
be moved to the end, proving $F^{2g}(W)=E^g(W)$. The converse returns
the normalized core but need not give its primitive period.

## 2. The delayed target queues

Before inward stage $i$, the low queue, after warm-up, contains input
digits with indices $i-r,\ldots,i-1$, in increasing order. The high queue
contains indices $L-i+r-1,\ldots,L-i+1$, in decreasing order.

The final low output at stage $i$ occupies column $i$. The final high
output occupies column $L+2r-i-1$, not $L+2r-i$; it is a new output,
whereas the retained high fields refer to the previous stage. In the
target $E^r(W)$, those columns require the queued input digits once
$i\ge r$, and the outer zero/maximum digits before that. For $r=1$, the
required high input digit is the one being chosen on the current edge,
so no high queue is needed.

This verifies both the target delay and its one-column asymmetry.

## 3. Odd and even central triangles

For odd input width $L=2i-1$, the first layer has no unprocessed input
digit, and its two $c$ and $d$ carry fronts must agree. In intermediate
row $X^j$, the remaining input gap is positions $i$ through $i+j-2$,
of width $j-1$. The retained high digit is position $i+j-1$.
Appending that digit on the high side gives the width-$`j`$ word paired
with its own reversal when forming the remaining central $Z^j$.

The central carry boundaries are separated by exactly $j$ positions,
so the subtraction term is $b^j$ times the high carry. Reversing and
adding again produces the width-$`j`$ middle of $X^{j+1}$. This is the
integer central-triangle formula in the main proof. The final target
has indices $i-r$ through $i+r-2$ in the original core, exactly the low
queue followed by the reversed high queue.

For even input width $L=2i$, the last inward edge supplies the same
input digit twice, hence $x=y$. Layer zero duplicates one central column;
its left and right carries must cross. Layer one has adjacent central
columns, so its new carry fronts meet without crossing. Its output
$X^2$ has no remaining gap.

For later row $X^j$, the gap is positions $i+1$ through $i+j-2$, of
width $j-2$. The retained high digit extends it to width $j-1$, giving
the even central-triangle formula. The final target corresponds to
original-core indices $i-r+1$ through $i+r-2$. The new low queue supplies
through index $i$; removing the newest high-queue entry removes the
duplicated index $i$, and reversing the rest supplies the remaining
indices in order. For $r=1$, the middle is empty as implemented.

Thus the two center tests account for every missing digit and every
duplicate column. The warm-up threshold leaves precisely the widths
$`L<2r-1`$ for separate finite checking; no other width is omitted.

## 4. Independent arithmetic and accepted-count checks

Run

```bash
python3 scripts/validate_long_core_padding_independently.py
```

The result is
[`results/long_core_padding_independent_validation.json`](../results/long_core_padding_independent_validation.json).
It records:

- 30,933 direct padding comparisons in bases 2 through 8, input widths
  zero through four, and one through three padding pairs. Of these,
  15,048 exercise undefined core-map inputs; padding remains undefined
  on every one.
- 20 accepted-word count comparisons for radii two and three, including
  both center parities at the warm-up threshold and two widths beyond
  it. A separate digit-based integer oracle checks 16,840 cores.
- 12,613 distinct transition sets traversed for those bounded count
  comparisons. These supplement the existing complete-graph checker;
  they are not themselves full graph classifications.

All checks pass. No extension from a fixed tested radius to all periods
is made. In particular, the two-core-map divisible-by-four obstruction
in [core-base-arithmetic.md](core-base-arithmetic.md) does not automatically
extend to longer normalized periods.

## 5. Resource-limit scope observed during review

At the reviewed revision, the generator checks its state/time budget
between graph-state expansions. The direct short-input enumeration after
the graph traversal is outside that budget, as is initialization. For
large $r$, the short-input work alone contains
$\sum_{L=0}^{2r-2}b^L$ cores. Thus a small `max_seconds` value does not
bound total runtime. This does not invalidate completed classifications,
but callers should not treat that parameter as a hard whole-run timeout.
Any future short-input cutoff must mark a negative result inconclusive
unless all omitted widths have another complete check.
