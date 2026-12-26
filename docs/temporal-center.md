# Center obstructions at every multiple of a schedule

**English** · [简体中文](temporal-center.zh-CN.md) · [Topic index](topics.md)

The [alternating case](alternating-strips.md) in bases five and seven
and [five joint overflow and carry patterns](neutral-windows.md) in
bases seven, ten and fourteen now have proofs for any number of
growing words. The argument below treats two words.

## 1. Results

Use the [paired-word model](paired-periods.md) for ordinary reverse-and-add
$T_b$. The question is whether
```math
W(k)=X U^k C V^k Y,\quad |U|=|V|=r>0,\qquad
T_b^p W(k)=W(k+h),\quad h>0
```
for all sufficiently large $k$. There is no upper bound on $p,r,h$ or
the finite words $X,C,Y$ in the following exclusions.

* **Base five also excludes alternating overflows.** The [six-layer
  exterior check](alternating-strips.md) forces an eight-layer radial
  cycle. Its center invariant has 92 vertices and 268 edges. The same
  article extends both alternating exclusions to any number of growing
  blocks.
* **In base seven no such return has strictly alternating overflows.**
  This includes nonconstant blocks. The exterior is forced onto a cycle
  of six radial layers. A six-vertex graph prevents that cycle from
  closing at the center.
* **In base ten two neutral patterns have no center at any positive
  multiple of their joint schedules.** One accounts for both decimal
  neutral cuts in the period-through-23 search. The second obstruction
  concerns a different pattern with period 24. This does not classify
  all schedules at period 24.
* The same method excludes five other neutral patterns and one specified
  nonconstant periodic strip in base thirteen. Bases five and fourteen
  give examples where different vertices with the same local label are
  useful for a successful proof.

Here are the neutral exclusions. A word in parentheses followed by a
power denotes concatenated copies. The words give the overflow $o$ and
the carry $c$ **together** in temporal order, with the convention of
[the exterior equation (3)](paired-periods.md#2-why-a-finite-graph-suffices-at-the-outside).
The last two columns count vertices and edges of independently checked
invariants for the two initial length parities.

| Base | $o$ | $c$ | Even | Odd |
| ---: | --- | --- | ---: | ---: |
| 5 | `00011100110010011` | `11010101101010010` | 28,124 / 181,987 | 24,473 / 166,961 |
| 7 | `001001` | `100100` | 4 / 4 | 4 / 4 |
| 7 | `(001001)^3` | `(100110110)^2` | 47 / 177 | 47 / 177 |
| 10 | `00001110001` | `00111010011` | 84 / 308 | 44 / 141 |
| 10 | `(0001)^6` | `(010100101011)^2` | 84 / 268 | 84 / 268 |
| 14 | `0101` | `0101` | 28 / 72 | 28 / 72 |
| 14 | `0010100101` | `0001011101` | 1,690 / 6,182 | 1,720 / 7,160 |

Simultaneous time rotations and complementing all carry bits are
included. Only the assumed part of the strip far from both boundaries
must follow the indicated pattern. The intervening finite center need
not repeat after a single copy of the schedule.

These are obstructions to specific returning structures. They allow
palindromes in the attempted return. They do not decide any unresolved
individual trajectory, including 196. For a positive control, in base
six the neutral schedule `0101` with carries `1010` has a center at its
third multiple, of radius 50. Testing the single schedule alone would
miss the [actual Lychrel families](base6-orbits.md).

The separate [affine graph theorem](alternating-groups.md) applies
the center criterion to whole arithmetic progressions. It rules out
the joint alternating pattern in 199 residue classes modulo 256,
including base fourteen and every multiple of four.

## 2. A group of phases and its possible successors

Write $`S(M)=[M]+[M^*]`$ with fixed-width reversal. With remaining
words $M,N$ in two successive phases use
```math
S(M)+\alpha b^{|M|}+\beta=b^d[N],\qquad |N|-|M|=u-d.
```
The ordinary mode O has $(u,d)=(0,0)$, H has $(1,0)$ and L has $(0,1)$.
At the center the width is $2R+e$ with $`e\in\{0,1\}`$. Overflow toggles
$e$, using H for an even input and L for an odd one. A neutral strip
leads to initial coefficients $(b^u c-1,1-b^d(1-c))$. This follows
by [removing neutral padding](paired-periods.md#3-realigning-at-the-center).
Complementing all digits in $M$ replaces $S(M)$ by $`2(b^{|M|}-1)-S(M)`$.
Thus complementing every remaining word replaces the two coefficients
by $b^u-2-\alpha,2-b^d-\beta$, giving the stated carry symmetry.

A pair of input sum $q$ and next high and low digits $y,x$ leaves
```math
A=q+b\alpha-b^u y,\qquad bB=q+\beta-b^d x,\qquad q'=x+y.
```
The ranges are $`-1\le A<b^u`$ and $1-b^d\le B\le1$, also for the
old coefficients. Group time from each L up to, but excluding, the
next L. Each group contains one H. A label $a$ records the position
in the group schedule and the coefficients at each phase in that
group. All three of the following data are local to $a$.

1. $D(a)$ is the required sum at L. Here $q+\beta$ is zero or $b$
   and $q+b\alpha+H$ must be a digit for a bit $H$. At $\beta=1$
   or $1-b$ the only possibility is $b-1$. Otherwise $q=-b\alpha-\beta$.
2. $S_a(t)$ is the set of next radial labels obtained by running the
   pair rule through this group from sum $D(a)$ to sum $t$ at the next L.
3. $K(a)$ is the ending sum for a terminal group, if possible. Without
   another pair there is one digit $z$ for an odd width and an empty
   gap of value zero for an even width. Test
   $2z+\alpha b^e+\beta=b^d z'$ at each step. The first L requires
   $2z=-b\alpha-\beta=D(a)$ and outputs the empty gap. All subsequent
   digits are determined. At the next L return twice its input digit.

Write $V(a)$ for the set of $t$ with $S_a(t)$ nonempty, together with
$K(a)$ when defined. Membership allows the next group boundary to be
compatible with another pair or a terminal gap. It is only a necessary
test when applied locally.

## 3. An invariant covering arbitrarily many periods

Use a finite directed graph $G$ with vertex labels $a_i$. Several
vertices may share one label. A closed walk spells a cyclic word of
groups, with one or more trips around the temporal schedule. We check
three conditions.

1. There is a closed walk reading some positive power of the initial
   word. Check for a cycle in the product of $G$ with the initial ring,
   keeping only equal labels.
2. The subgraph consisting of edges $i\to j$ with $`K(a_i)=D(a_j)`$ is
   acyclic.
3. Form raw children $(i,a)$ when $`a\in S_{a_i}(D(a_j))`$ for some
   $i\to j$, with $V(a)$ nonempty. Put an edge
   $(i,a)\to(j,a')$ precisely when $i\to j$ is present,
   $`a\in S_{a_i}(D(a_j))`$ and $D(a')\in V(a)$. Keep every edge
   on a directed cycle. There is a label-preserving graph homomorphism
   from this cyclic part back to $G$.

**Proof of exclusion.** Suppose a center exists at finite radius and
some winding. Repeat its temporal data sufficiently many times to spell
a multiple of the walk in condition 1. At each remaining radius, if
the current cyclic word is spelled by a closed walk in $G$, every
pair removal in the actual center gives a closed walk in the raw
children. Indeed the required sums hold across each group boundary,
and the remaining center witnesses the viability tests. Every edge
of that walk belongs to the cyclic part. Condition 3 sends it back to
a closed walk in $G$ spelling the new word. Induction reaches the
empty or single-digit gap. That gives a cycle forbidden by condition 2.
This proves the claim even if $G$ contains words with no actual
realization.

The [C++ constructor](../scripts/temporal_center.cpp) discovers $G$
by successive expansions, trimming edges outside strongly connected
components and merging equal labels with identical successor or
predecessor lists. Joint color refinement helps find a map from one
layer to the preceding one. Neither equal graph sizes nor the correctness
of these heuristics is needed in the proof. The [Python verifier](../scripts/verify_temporal_center.py)
receives the final graph and the proposed images of cyclic children.
It enumerates the carry bits directly, reconstructs even children
absent from the map and checks every cyclic edge by two graph passes.
For instance, the base-five even invariant has 157,622 raw children
and 991,464 raw edges. The map must cover 38,893 children and 241,855
cyclic edges. The reported discovery depth is a diagnostic.

## 4. A nonconstant exterior in base seven

Rotate time to O followed by an overflow. At a fixed exterior depth
assume that the cut is identical in each two-step group. It consists
of $(a,d)$ for O and $(z,c)$ for H, starting with all entries zero.
To check whether the next cut is also identical, form a graph of
sums $q$ at the O inputs. For bits $h,k$, the O outputs are
```math
y=q+ba+h,\qquad x=(q+d)\bmod b,\qquad s=x+y.
```
The H outputs are $`Y=z+k,\ X=(s+c)\bmod b`$. Require all digits
in range, both high digits positive at the outermost layer, and
$`-1\le s-bk<b`$. Add an edge $q\to X+Y$ with label
```math
(-h,\lfloor(q+d)/b\rfloor,s-bk,\lfloor(s+c)/b\rfloor).
```

In base seven the following is the complete list obtained by retaining
cyclic edges at each cut. Each entry `q / j` gives a self-loop at sum
$q$ with next cut $j$. There are no other edges on closed walks and
each listed loop has unique output digits.

| Cut | $(a,d,z,c)$ | Sum / next cut |
| ---: | --- | --- |
| 0 | outermost | 5 / 1, 6 / 2 |
| 1 | $(-1,0,4,1)$ | 8 / 3, 9 / 4 |
| 2 | $(0,0,5,1)$ | |
| 3 | $(-1,1,3,0)$ | 9 / 5 |
| 4 | $(0,1,4,0)$ | |
| 5 | $(-1,1,6,0)$ | 6 / 6, 7 / 7 |
| 6 | $(-1,1,0,0)$ | |
| 7 | $(0,1,1,0)$ | 3 / 8, 4 / 9 |
| 8 | $(-1,0,1,1)$ | |
| 9 | $(0,0,2,1)$ | 3 / 10 |
| 10 | $(0,0,-1,1)$ | 5 / 1, 6 / 2 |

A closed temporal walk therefore selects one loop throughout. Induction
from the root proves the required two-phase homogeneity at each fixed
depth. The only radial cycle is $1,3,5,7,9,10$. The long strip must
follow it, since a paired return gives a closed radial walk of length
$g/2$ there. In particular $24$ divides $p$.

For any two-phase cycle of this kind, choose a common remaining width
$2R+e_i$ covering the deviations from the strip. At an L step remove
one extra pair $Y,X$ from the next word. This changes the H coefficients
$(z,c)$ to $(z-Y,c-X)$, since the old right side is
$`Y b^{|M|}+b[N]+X`$. The next three phases O, H, O use the next radial
cut. Repeat around the ring. Either parity and any starting radial
offset give rotations of this same group word. As the original period
closes, the number of extra removed pairs is $g/2$, a multiple of
the ring length. Hence Section 3 applies. In base seven the ring
itself is an invariant with six vertices, six edges and no terminal
edges. This proves the all-period alternating exclusion.

The identical alignment excludes the specified base-thirteen exterior
ring
```math
(-1,0,10,1),\ (0,1,4,0),\ (0,0,2,1),\ (0,0,5,1),\ (0,0,-1,1).
```
It is reachable by the first pair at $q=11$ and gives a 55-vertex,
117-edge invariant. Here other alternating exteriors have not been
eliminated.

## 5. Reproduction

~~~sh
python3 -B scripts/verify_temporal_center.py --keep build/temporal
python3 -B scripts/verify_temporal_center.py --read build/temporal
~~~

The first command compiles the constructor or accepts `--bin-dir`.
The second checks the written certificates without a C++ compiler.
The [report](../results/temporal_center.json) includes the phase
and strip data, graph counts, certificate digests and source digests.
A limit or a failed check gives no exclusion.
