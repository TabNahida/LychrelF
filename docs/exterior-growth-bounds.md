# Endpoint potentials and the base-six period-sixteen exclusion

**English** · [简体中文](exterior-growth-bounds.zh-CN.md) · [Topic index](topics.md)

## 1. Result

Every base-six one-constant-run boundary cycle satisfies

```math
\boxed{\frac p3\le g\le\frac p2,} \qquad\text{(1)}
```

where $p$ is its period and $g$ its total digit-length growth.
Together with the [digit-sum condition](one-run-reverse-automaton.md)
$5\mid g$, this excludes period sixteen: (1) permits only $g=6,7,8$,
and none is divisible by five.

Combining the previously certified exclusions at periods four, eight,
and twelve with the bulk-period condition $4\mid p$ gives

```math
\boxed{p\ge20,\qquad4\mid p,\qquad5\mid g,
       \qquad p/3\le g\le p/2.} \qquad\text{(2)}
```

These are necessary conditions for the fixed-boundary, one-growing-run
mechanism. No new Lychrel family or exclusion of general base-six
trajectories is claimed. The endpoint inequalities themselves apply to
any growing return whose leading and trailing digits recur, even when
the interior has a different structure; the modular growth condition
used in (2) has the stated one-constant-run scope.

## 2. The exact endpoint equations

Take an integer with at least two canonical base-$`b`$ digits. Write
$`x\in\{0,\ldots,b-1\}`$ for its last digit and
$`y\in\{1,\ldots,b-1\}`$ for its leading digit. Let
$`h\in\{0,1\}`$ be the carry entering the leading column from the
interior during reversal and addition. The exterior low carry is zero,
so, with $s=x+y$,

```math
x'=s\bmod b,\qquad
\delta=\left\lfloor\frac{s+h}{b}\right\rfloor,\qquad
y'=\begin{cases}s+h,&\delta=0,\\1,&\delta=1.\end{cases} \qquad\text{(3)}
```

Here $\delta$ is exactly the digit-length increase, either zero or one.
The sum has no leading zero: if $\delta=0$, then $s+h\ge y\ge1$;
if $\delta=1$, its new leading digit is one.

Allow either carry $h$ independently at every step. This gives a finite
directed multigraph with $b(b-1)$ states $(x,y)$ and $2b(b-1)$ edges.
Every actual reverse-and-add step supplies one edge. Some edges may not
be compatible with the interior of a chosen full family, so endpoint
paths are necessary conditions, not full family certificates.

For a fixed-boundary family $N(k)$ with
$T_b^pN(k)=N(k+g)$, the leading and trailing digits are unchanged on
return. If a boundary word is empty, its endpoint is the repeated digit
and is still fixed. Choose $k$ sufficiently large to have at least two
digits. The $p$ transitions form a closed walk in (3), and their overflow
labels sum to $g$. The same argument applies after a finite preperiod,
by starting at the first recurring phase.

## 3. Integer potential certificates

Give every endpoint edge $u\to v$ a cost

```math
w(u,v)=a\delta+c.
```

Suppose an integer-valued potential $P$ satisfies, for every edge,

```math
w(u,v)+P(u)-P(v)\ge0. \qquad\text{(4)}
```

Summing (4) around a closed walk cancels all potential terms. Therefore

```math
ag+cp\ge0. \qquad\text{(5)}
```

This is an algebraic certificate on a finite graph. It has no bound on
the number of radial layers or on the boundary width. Bellman-Ford is
used only to find the potentials; checking their values in (4) is
independent of how they were found.

### 3.1 Explicit base-six potentials

Use $a=3,c=-1$ for the lower bound and $a=-2,c=1$ for the upper bound.
The following table gives the pair $`(P_L(x,y),P_U(x,y))`$ at all thirty
states. Columns are the leading digit $y$ and rows the last digit $x$.

| $x\backslash y$ | 1 | 2 | 3 | 4 | 5 |
| --- | --- | --- | --- | --- | --- |
| 0 | $(0,-3)$ | $(0,0)$ | $(0,0)$ | $(0,0)$ | $(0,0)$ |
| 1 | $(-1,-2)$ | $(-1,-2)$ | $(0,0)$ | $(0,0)$ | $(0,0)$ |
| 2 | $(-1,-1)$ | $(-2,-1)$ | $(-2,-1)$ | $(0,0)$ | $(0,0)$ |
| 3 | $(-1,-1)$ | $(0,0)$ | $(-2,-1)$ | $(-2,-1)$ | $(0,0)$ |
| 4 | $(-1,-1)$ | $(0,0)$ | $(0,0)$ | $(-3,0)$ | $(-3,0)$ |
| 5 | $(0,-2)$ | $(0,0)$ | $(0,0)$ | $(0,0)$ | $(-3,0)$ |

Substituting the sixty transitions (3) into this table gives

```math
3\delta-1+P_L(u)-P_L(v)\ge0,\qquad
1-2\delta+P_U(u)-P_U(v)\ge0. \qquad\text{(6)}
```

For example, from $(0,1)$ with $h=1$, the edge is $(0,1)\to(1,2)$
with $\delta=0$. Both reduced costs in (6) equal zero. From $(3,3)$
with $h=0$, the edge is $(3,3)\to(0,1)$ with $\delta=1$; the lower
reduced cost is $3-1-2-0=0$, and the upper reduced cost is
$1-2-1+3=1$.

Summing (6) proves $3g-p\ge0$ and $p-2g\ge0$, hence (1).
Both bounds are sharp for the endpoint graph:

```math
(0,1)\xrightarrow{h=1,\delta=0}(1,2)
\xrightarrow{h=0,\delta=0}(3,3)
\xrightarrow{h=0,\delta=1}(0,1)
```

has $(p,g)=(3,1)$, while

```math
(3,1)\xrightarrow{h=1,\delta=0}(4,5)
\xrightarrow{h=0,\delta=1}(3,1)
```

has $(p,g)=(2,1)$. These endpoint examples are not asserted to lift to
full one-run families. They show why no stronger mean-growth interval
can be obtained using this endpoint graph alone.

## 4. Complete period-sixteen coverage

For base six, the cyclic bulk orbit is $(1,2,4,3)$. A period-sixteen
return therefore has $\gcd(2^{16}-1,5)=5$, and the digit-sum theorem
requires $5\mid g$. Among all $2^{16}-1=65,535$ nonzero overflow
patterns, the modular filter leaves only

```math
g\in\{5,10,15\}.
```

There are $\binom{16}{5}+\binom{16}{10}+\binom{16}{15} =4368+8008+16=12,392$ such patterns. The other 53,143 are excluded
modularly. The endpoint inequalities exclude all 12,392 survivors:
$g=5$ violates $3g\ge16$, and $g=10,15$ violate $2g\le16$.
Thus every nonzero pattern is excluded, independently of boundary
width, without expanding a full radial carry graph.

### 4.1 Phase rotations and the initial bounded experiment

The prescribed bulk sequence has primitive period four. Rotating a
joint bulk/overflow cycle by a multiple of four preserves the phase-zero
bulk digit and gives an equivalent family after relabelling phases.
Any finite run-length offset introduced by this relabelling can be
absorbed by shifting the parameter domain. The canonical representative
of an overflow pattern is therefore its lexicographically smallest
rotation by $0,4,8,12$ positions.

Rotations by one, two, or three positions must not be applied to the
overflow word alone: they change its alignment with the fixed bulk
sequence. The reduction retains this distinction.

Before deriving the potentials, an exact first-layer scan found no
admissible exterior layer for any modular survivor. The rotational
accounting was:

| Growth | Original patterns | Representatives | Orbit sizes |
| --- | ---: | ---: | --- |
| 5 | 4,368 | 1,092 | 1,092 orbits of size 4 |
| 10 | 8,008 | 2,016 | 1,988 orbits of size 4; 28 of size 2 |
| 15 | 16 | 4 | 4 orbits of size 4 |
| Total | 12,392 | 3,112 | |

This finite observation motivated the stronger potential proof. All
representatives and their orbit counts are retained in the artifact;
the proof of exclusion relies on the sixty-edge certificates, rather
than on the scan or on stored graph digests.

An initial pruning observation was also checked: four consecutive
nonoverflow steps cannot occur in a base-six endpoint cycle. After the
first such step, the next leading digit is at least the last digit,
and the latter at least doubles on subsequent nonoverflow steps. Four
such steps would require a last digit at least eight. Similarly, four
consecutive overflow steps are impossible: after an overflow the leading
digit is one; further overflows require last digit at least four and
advance it modulo six, forcing a zero last digit before a fourth
overflow. These local forbidden words prune many patterns but do not
alone explain all empty first layers. The potential argument does.

## 5. Verification, artifacts, and the next unresolved period

The implementation is
[`exterior_automaton.py`](../lychrelf/exterior_automaton.py).
The full potential tables, all sixty labelled edges with reduced costs,
the two tight endpoint walks, and all 3,112 rotation representatives
are saved in
[`exterior_growth_bounds.json`](../results/exterior_growth_bounds.json).

The independent validator imports no automaton implementation. It
reconstructs the complete endpoint edge set from integer addition,
checks all 120 integer inequalities, validates the tight walks, verifies
the modular divisor and all pattern counts, and reconstructs the
rotation orbits. Its record is
[`exterior_growth_bounds_validation.json`](../results/exterior_growth_bounds_validation.json).

Tests additionally compare endpoint transitions with direct integer
reverse-and-add in bases three through seven and compare endpoint-cycle
existence with the radial graph's first-layer condition for every
base-six period-four and period-eight pattern.

```bash
python3 scripts/certify_exterior_growth_bounds.py
python3 scripts/validate_exterior_growth_bounds.py
python3 -m unittest tests.test_exterior_automaton
```

At period twenty the endpoint graph admits growth values $7,8,9,10$;
the modular condition leaves only $g=10$. Both necessary conditions
are compatible there. The exact endpoint scan covers all
$\binom{20}{10}=184,756$ patterns, reduced to 36,956 representatives
under rotations by four. Exactly 182 representatives, covering 886
original patterns, have a nonempty endpoint-cycle language. The full
survivor list is saved, and a second Boolean endpoint propagation
independently reproduced it. No assertion about their interior carry
closure follows. The period-twenty one-run existence question remains
unresolved by this work.

The subsequent [equality-language analysis](exterior-equality-language.md)
classifies these endpoint survivors exactly. At $g=p/2$, every edge has
zero upper-potential reduced cost; the recurrent subgraph has components
of only eight and two states. A finite return-atom grammar generates all
182 bulk-aligned period-twenty representatives. This is an exact
compression of the exterior problem, not an interior-closure decision.

A later [block-lift induction](exterior-block-period-twenty.md) closes the
period-twenty question for one-constant-run families and raises the
minimum possible period to twenty-four. The endpoint bounds and grammar
remain valid necessary conditions for subsequent research.
