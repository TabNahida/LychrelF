# Checking every width for intermediate palindromes

**English** · [简体中文](visit-search.zh-CN.md) · [Topic index](topics.md)

The [census](shift-visits.md) has a finite base limit and **no digit limit**. It asks when a nonpalindromic $x>0$ satisfies $T_b^p(x)=bx$ with a palindrome at time $i$, $1\le i<p$. Base 2 gives no case by the [outer-column equation](shift-rigidity.md) and the [power-of-two certificate](shift-certificate.md).

## Reading a shift from both ends

Set $r=p-1$ and $m=2^r$. The last addition is the only one that increases the width, since a zero units digit forces an overflow. Thus the leading digit of $x$ is 1. At a cut, record $(h,l,A,F,u,v)$. Read $h$ from the left of $x$ and $l$ from the right of $bx$. The $r$ bits of $A,F$ record the outgoing high and incoming low carries in time order, earliest bit most significant. The last addition has its own bits $u,v$. Write $(H,L,C,D,U,V)$ at the next cut.

Start with $s=h+L$. For each of the first $r$ additions take the bits $a,f,c,d$ of $A,F,C,D$ in order. Require both $s+c-ba$ and $s+f-bd$ to be digits. Replace $s$ by their sum. The final sum $y$ must satisfy

```math
y+U=bu+H,\qquad y+v=bV+l.
```

Begin at $(1,0,0,0,1,0)$. At that cut $y=b$. Before the last addition there is no outer carry and no carry enters from the units end. Induction gives $D=0$ and $b=m(1+L)+C$ there. In particular $m\le b$. Exclude $b=2^p$ by the [palindromic input theorem](pal-shift.md). This leaves 171,125,648 triples in bases 3 through 1,000,000.

Reflect a cut by swapping each adjacent pair of fields. Reflection reverses every edge. A path of length $j$ ending at a fixed cut closes at width $2j$. An edge to the reflection of the present cut closes at width $2j+1$. Conversely any solution gives such a path. Reading the high and low digits back reconstructs the input. The carries and added digits at every time are determined by this input, so distinct paths at the same width count distinct inputs.

## Which times are palindromes?

At unchanged width the result is a palindrome exactly when the addition has no carries. For necessity, assume the outside carries are both zero at a pair. Equal output digits give $s+c=s-bd$, forcing $c=d=0$. Induct inward. Sufficiency follows by symmetry. Thus the bit for time $i$ must vanish in every carry word along a path. This also proves the test used in the [universal bound](visit-chain.md).

## Two exhaustive searches

The [first program](../scripts/shift_visits.cpp) reverses each addition separately. With the next sum known, trying $d$ fixes $2s+c$ and hence both unknowns. Breadth-first search gives the minimum width. For large queues it restarts as a simple-path search. Deleting a loop preserves the closing test. The [second program](../scripts/audit_shift_visits.cpp) uses a weighted identity followed by a forward replay.

```math
m(h+L)+C=y+b(A+D)-F.
```

For each possible $D$, division by $m$ determines $L,C$. Only a short list of $D$ is needed. If $d\ne a$ first occurs, $s=b-1$, $c=a$ and $d=f\ne a$. The sum stays at $b-1$ until the first $a=f$. Then it becomes 0 or $2(b-1)$. After $j$ further additions its distance from that extreme is at most $2(2^j-1)$, strictly less than $b-1$ since $j\le r-2$ and $m\le b$. So $D=A$ or $D$ flips one interval of $A$, starting at any differing bit of $A,F$ and running through the end of that consecutive stretch of differences.

Both programs abort on an unresolved path beyond their stack limit. Neither limit was hit. They agree on every positive triple and every minimum. The [width program](../scripts/visit_widths.cpp) tries every $D$ without this shortcut for the 73 positive triples. It remembers the bits still zero and counts paths by length with exact integers. [Python](../scripts/shift_visits.py) recomputes these counts by single-step inversion and replays each witness as an ordinary integer.

## Why the width test terminates

For a shortest witness of width $d$, take $z=x(b^{d+g}+1)$ for any $g\ge0$. This places two copies of $x$ around $g$ zeroes. Before the final addition each block retains width $d$. Reversal and addition therefore commute with multiplication by this factor up to and including the last addition. The shift and the exact palindrome times persist. Checking widths below $2d$ suffices.

Lean proves [duplication](../formal/VisitCopies.lean), [the bound](../formal/VisitLimit.lean), [the nine-digit family](../formal/VisitChain.lean) and [71 concrete witnesses](../formal/VisitWitnesses.lean). The [replay report](../results/shift_visits_lean.json) records both kernels. The range exclusions, minima and counts rely on the finite searches.

```sh
xmake -b shift_visits
xmake -b audit_shift_visits
xmake -b visit_widths
python3 scripts/shift_visits.py
python3 scripts/shift_visits.py --search --workers 3
python3 scripts/shift_visits.py --lean
```
