# Independent review of the periodic bulk obstruction

**English** · [简体中文](periodic-bulk-review.zh-CN.md) · [Topic index](topics.md)

## Conclusion and scope clarification

The algebraic absorption theorem, the all-base recurrent classification,
and their implementation in [`periodic_bulk.py`](../lychrelf/periodic_bulk.py)
have no identified mathematical gap. The review covers the claims in
[`periodic-bulk-dynamics.md`](periodic-bulk-dynamics.md), with the following
explicit hypothesis:

> Both outermost paired growing interiors have digit periods dividing
> two, with fixed finite exterior boundaries in each recurring phase.

Under this hypothesis, every positive-growth return has two constant
outermost interiors in every recurring phase. A period-two word paired
against an unrelated higher-period word is outside this theorem: their
common radial period could exceed two. The opening theorem's wording
was flagged for clarification so that “either” cannot be read as omitting
the hypothesis on the other paired interior. The theorem statement now
includes that hypothesis explicitly.

No new complete graph enumeration was performed for this review. The
existing independent validator already checks the finite graphs with
cyclic carry enumeration and a separate component algorithm.

## Carry direction, overflow, and finite families

For period two, unless both raw sums equal $b-1$, the cyclic carry
solution is unique. The relation $`d_i=c_{i+1}`$ satisfies the reversed
direction because $`c_{i+2}=c_i`$. Consequently the two unshifted output
words agree exactly. When both raw sums equal $b-1$, both output words
are already constant, including the independently selected zero and
maximum-digit outputs.

An overflow changes the high radial index by one. Therefore the two
successor words are $(u,\mathrm{swap}(u))$, unless they are already
constant. Their next raw sums are constant, and a cyclic carry pattern
for constant raw sums yields constant outputs in every case. This covers
the identity carry map at sum $b-1$, as well as the two unique-carry
regimes. Constant paired interiors form an absorbing set. A closed walk
containing any overflow must therefore lie wholly inside that set.

The necessary finite-family reduction is sound when applied away from
both the fixed exterior boundaries and the inner ends of the growing
regions. At most one complete carry period is needed to settle either
direction, and the overflow shift requires one more position. A single
sufficiently large parameter accommodates these margins across every
phase of a fixed finite return. With additional growing regions, their
details can influence the incoming carries, but both carry choices were
already allowed. Thus only the outermost paired regions are constrained,
without assuming that the intervening structure has been solved.

## Complete recurrent-state classification

Any nonconstant recurrent state must be diagonal $(u,u)$, with zero
overflow on its recurrent edges. A nondiagonal swapped state maps to
constants and cannot lie on a nonconstant cycle. Other unequal constant
pairs either map to a diagonal state or to the four extreme pairs, so
they do not add further recurrent states.

Write $`x=u_0+bu_1`$ and $M=b^2-1$. The column equations give

```math
x'=2x-Mc_0.
```

For $`0<x<M`$, this agrees with doubling modulo $M$, except that a
critical $x=M/2$, when integral, allows the two extreme representatives.
That critical word has equal digits $(b-1)/2$, and is not a nonconstant
recurrent state. It is also absent from the periodic residue list.

Factor $M=2^\nu m$, with $m$ odd. A residue can return only if
$(2^p-1)x\equiv0\pmod M$, which forces $2^\nu\mid x$. Conversely
doubling permutes these residues because it is invertible modulo $m$.
The digit carry needed for each of these residue transitions exists:
choose $c_0=0$ when $`2x<M`$ and $c_0=1$ when $`2x>M`$; ordinary
two-column addition then returns the terminal carry to $c_0$.

This proves the complete list of $m-1$ nonzero diagonal residues plus
the four ordered pairs of extreme constant words. The same-extreme
pairs have constant-carry self-loops; the mixed pairs have self-loops
because the two identity-carry choices are independent.
Hence there are precisely $m+3$ recurrent states.

For the nonconstant count, a constant nonextreme word has
$x=d(b+1)$, with $1\le d\le b-2$. Since

```math
\nu_2(b^2-1)=\nu_2(b-1)+\nu_2(b+1),
```

the periodic-residue condition reduces to
$2^{\nu_2(b-1)}\mid d$. There are exactly
$\mathrm{oddpart}(b-1)-1$ such digits. Subtracting them from
the $m-1$ nonzero diagonal states gives

```math
\mathrm{oddpart}(b^2-1)-\mathrm{oddpart}(b-1).
```

This verifies the counting formula also in odd bases, where the
power-of-two divisor is essential.

## Synchronization and template alignment

Synchronizing the necessary bulk graph and the true endpoint graph on
their overflow label preserves every returning family: both projections
of a full return are closed walks, so restricting to recurrent edges
before forming the product loses none. Matching the overflow alone is
still a necessary condition; it does not match all boundary carries.

For a one-digit prefix and suffix around three-digit repeated words,
the first high bulk digit is at radial depth one. Thus the conventional
left word is $`(h_1,h_2,h_0)`$. Reading the conventional right word from
the least significant side gives $`(l_0,l_2,l_1)`$. These are the alignments
used by the probe. Selecting recurrent starting bulk states does not
cover arbitrary transient seeds; the document correctly preserves this
limitation, the fixed boundary sizes, and the finite step limit.

## Targeted supplementary checks

The review script uses an independent closed-form transition expression.
Let $`R=s_0+bs_1`$. Outside the critical case $R=M$, the common unshifted
output has numerical value

```math
R-M[R>M],
```

with low outer carry $`[R>M]`$ and high outer carry
$`\lfloor(s_0+[R>M])/b\rfloor`$. At $R=M$, it enumerates the four
independent extreme output pairs. This expression verifies both the
output digits and the carry labels without invoking the implementation's
periodic-carry routine.

Targeted states include all-complementary sums, the two sides of the
carry threshold, extreme words, the odd-base critical half word, and
deterministic random cases in bases 2, 3, 17, 32, 127, 128, 1286, and
1,000,003. Periodic residue successors are also sampled in each base.
Every overflow successor is checked for absorption on the following step.
The exact check counts are saved in
[`periodic_bulk_review.json`](../results/periodic_bulk_review.json).

```bash
python3 scripts/review_periodic_bulk.py
```

The finite checks support the implementation audit. The unrestricted
base and boundary quantifiers rely on the algebra above, rather than
on these samples.
