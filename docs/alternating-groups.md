# A necessary base congruence for alternating neutral returns

**English** · [简体中文](alternating-groups.zh-CN.md) · [Topic index](topics.md)

## 1. Statement

Consider ordinary reverse-and-add in base $b\ge3$ and a
[paired return](paired-periods.md)
```math
W(k)=X U^k C V^k Y,\qquad |U|=|V|\ge1,\qquad
T_b^p W(k)=W(k+h),\quad h\ge1
```
for all sufficiently large $k$. Assume there is a neutral part of
the growing strip. In the notation of the [temporal center
equations](temporal-center.md#2-a-group-of-phases-and-its-possible-successors)
the strip has a constant radial cut at each phase, with opposite
digits summing to $b-1$. Let $o$ denote the overflow sequence and
$c$ the carry sequence of this cut.

**Theorem, with finite certificates.** If **both** $o$ and $c$
alternate strictly, one of the following conditions is necessary.

* $b$ is even, $b\equiv2\pmod4$ and $b\not\equiv14\pmod{32}$.
* $b$ is odd and $b\equiv9\pmod{256}$.

There is no upper bound on the return period or on the lengths of
the fixed words. The exclusion covers 199 of the 256 residue classes,
including 127 of the 128 odd classes. In base nine the independent
[growth upper bound](growth-means.md) of $3/7$ also rules out strict
alternation, which would require growth $1/2$. Thus the congruence
and this bound together require $b\ge265$ for odd bases. They provide
no example at 265. Base six is a positive control at period twelve.

Strict alternation of the overflow alone, with different carries or
a different strip, is a separate problem. In particular the
[base-seven exterior argument](temporal-center.md#4-a-nonconstant-exterior-in-base-seven)
excludes all alternating paired returns there. General Lychrel
numbers need not use such returns. Base ten passes the necessary
even-base congruence, leaving its existence problem unchanged.

## 2. A four-step invariant

An even number of overflows is necessary since the digit growth is
$`2h|U|`$. Start at an L step, where the unconsumed center changes from
odd length to even. The four modes repeat as L, O, H, O. Both possible
starting parities give the same groups after rotation. If the
alternating carries differ from the overflow bits, complement the
remaining words as in the [center equations](temporal-center.md#2-a-group-of-phases-and-its-possible-successors).
Thus the initial group is always
```math
P=((0,1),(-1,0),(b-1,1),(-1,0)).
```
It suffices to prevent the cyclic word $P^w$ from closing at any
finite radius for all $w\ge1$.

A vertex has a label $x=((a,d),(i,f),(u,v),(j,z))$ and a required
input sum $D_x=q$. At L, $q+d$ is 0 or $b$, $0\le q\le2b-2$ and
$-1\le q+ba\le b-1$. These conditions select a unique sum.
The ordinary coefficients have first entry $-1$ or 0 and second
entry 0 or 1. At L the second entry ranges from $1-b$ to 1. At H
the first entry ranges from $-1$ to $b-1$.

For adjacent vertices $x,y$, set $t=D_y$. There are two possibilities.

1. **Terminal gap.** Require $q$ even, $q+ba+d=0$ and $i+f=0$.
   The digits $s=u+v$ and $r=2s+bj+z$ must be in range and
   $2r=t$. This is exactly the empty or single-digit transition.
2. **Another pair.** Choose seven bits $`h_0,h_1,c_1,h_2,c_2,h_3,c_3`$.
   Put $`y_0=q+ba+h_0`$ and call the low digit $x_0$. Define

   $$J_1=b(i-c_1)+f+h_1,\quad J_2=u+h_2+v-bc_2,\quad J_3=b(j-c_3)+z+h_3.$$

   The successive sums are
   $`q_1=x_0+y_0`$, $`q_2=2q_1+J_1`$, $`q_3=q_2+J_2`$ and
   $`t=2q_3+J_3`$. In particular

   $$4x_0=t-4y_0-2(J_1+J_2)-J_3. \qquad\text{(1)}$$

   Require integrality. The other three high digits are
   $`y_1=q_1+bi+h_1`$, $`y_2=u+h_2`$ and $`y_3=q_3+bj+h_3`$.
   The low digits are $`q_2-y_1,q_3-y_2,t-y_3`$. All eight digits
   must be in range and $`-1\le q_2-bh_2\le b-1`$. The child label is

   $$\left((-h_0,(q+d)/b-x_0),\ (-h_1,c_1),\ (q_2-bh_2,c_2),\ (-h_3,c_3)\right). \qquad\text{(2)}$$

The rules follow by comparing the high and low digit coefficients
in each mode. In particular the first digit choice has been eliminated
without enumerating a number of digits that depends on $b$.

## 3. Proof over unbounded progressions

A template is a directed graph with vertices whose nine entries
(the four coefficient pairs and $D$) are integer affine functions
of $k$ for $b=B+Sk$, $k\ge0$. A step $S=0$ describes a single
base. The six bit positions and the quotient $(q+d)/b$ are constant.
The verifier checks them, the required sum and all label bounds at
the start and in the direction of increasing $k$. These are linear
identities or inequalities. Each graph has a self-loop at $P$.

For each arc the verifier considers every bit choice in (1). Split
the progression into at most four subprogressions so that all
slopes, including that of $b$, are divisible by four. The residue
in (1) is then constant. All integral child labels are affine.
Both possible L quotients of a child are tried with the constraints
on $D$ above. Every other test is a list of affine inequalities
and a congruence modulo 1, 2 or 4. For example, if the left side
minus the right side of an inequality is $A+Bk\ge0$, it gives a
lower bound for $`B>0`$, an upper bound for $`B<0`$, and a constant
test otherwise. Intersect the integer bounds with $k\ge0$ and
check one period of the residue starting at the resulting lower
bound. For the one-step viability test on a child the denominators
can be cleared by multiplying the slacks by four before testing
the congruence.

On each subprogression use the following checks on the **union**
of all possibilities admitted by these inequalities.

* The graph of arcs allowing a terminal gap has no directed cycle.
* For consecutive arcs $x\to y\to z$, take a child $u$ on the first
  and a child $v$ on the second. Include $u\to v$ if $u$ can produce
  either a terminal gap or another pair ending at $D_v$. The three
  tests can even hold at different parameter values. Retain every
  arc on a directed cycle in this new graph. All retained arcs must
  occur in the original graph with identical affine labels.

For any fixed parameter and any winding, a genuine center gives a
closed walk starting at $P$. Removing a pair produces a closed walk
of children satisfying the tests at that same parameter. Every arc
on that walk therefore belongs to the union's cyclic part and is
covered by the original graph. The walk can be lifted back to the
template at the new radius. Induction reaches the terminal gap,
contradicting the first check. Using unions can admit extra walks
but cannot lose a true one. This proves the exclusion for the whole
progression. There is no inference from stability in a finite list
of bases.

For example, for $b=8+4k$ the graph is complete on $P$ and
```math
((0,1-b/2),(-1,1),(b-1,1),(-1,0)).
```
Their demands are $b-1$ and $b/2-1$. Both are odd. The two
subprogressions starting at 8 and 12 with stride eight give
21 and 20 candidate child arcs respectively. Exactly the four
arcs of the original graph survive on cycles in either case.

## 4. Evidence and reproduction

~~~sh
python3 -B scripts/verify_alternating_groups.py --saved
python3 -B scripts/verify_alternating_groups.py --bin-dir build/native
python3 -B -m unittest tests.test_alternating_groups
~~~

The first command checks the [stored graphs](../results/alternating_groups.json)
without running the discovery program. The second also builds the
proposals anew, using a [C++ solver](../scripts/alternating_groups.cpp)
that works backwards from $t$ and eliminates each ordinary sum by
division by two. Omit `--bin-dir` to compile temporary binaries.
The solver proposes graphs at two bases in a progression. Matching
their labels and extrapolating gives candidates. Only the
[forward verifier](../scripts/verify_alternating_groups.py) certifies
the progression. Its checks use exact integers. Both commands accept
`--workers 1` for a sequential replay.

The 79 templates comprise 60 infinite progressions and 19 singletons.
They contain 12,223 vertices and 34,870 arcs in total. The checker
uses 198 subprogressions and tests 650,160 candidate child arcs,
of which 115,309 lie on cycles. There are no terminal arcs in these
templates. For bases three and five the separate
[graphs retaining parents](temporal-center.md#3-an-invariant-covering-arbitrarily-many-periods)
have 95 and 109 vertices. They contain some terminal arcs, but
the terminal subgraphs are acyclic. The two raw graphs and their
maps are included in the same report.

All positive steps divide 524,288. The checked list covers each
required base exactly once up through 557,059 and over a complete
period thereafter. This proves coverage even for the singletons and
early exceptions in the progressions. For example the graph at 33
has 33 arcs and the family $161+128k$ uses only 23. Treating the
first member as a routine continuation of the second graph would
miss ten cyclic arcs.

The [tests](../tests/test_alternating_groups.py) compare the forward
calculation with raw digit choices in bases 3 through 13. They also
reject a missing cyclic arc, a missing root loop, a changing bit
and an incorrect demand. A separate test compares the residue and
interval routine to explicit small grids and to a singleton at a
70th power of ten. No part of this graph proof is assumed in the
two Lean modules.
