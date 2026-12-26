# Exact endpoint language at the maximal base-six growth rate

**English** · [简体中文](exterior-equality-language.zh-CN.md) · [Topic index](topics.md)

## 1. Result and scope

The endpoint bound $g\le p/2$ has a useful equality case. Every closed
base-six endpoint walk with $g=p/2$ lies entirely in the zero-reduced-cost
graph of the [upper potential](exterior-growth-bounds.md). That graph
has thirty labelled edges, of which only seventeen lie on cycles.
Its two cyclic strongly connected components have eight and two states.

The resulting cyclic overflow language has a simple exact description:

> A word is either strictly alternating, or is a cyclic rotation of a
> nonempty concatenation of atoms
> $W(a,t)=0(01)^a0(01)^t11$, where $`a\in\{0,1\}`$ and $t\ge0$.

Each atom has length $4+2a+2t$ and equally many zeros and ones.
This classifies all endpoint words at maximal growth, at every even
period. For one-run period twenty, the formula
reduces the 182 bulk-aligned representatives to explicit finite atom
descriptions. It does not remove any of the 182 cases by itself and
does not decide whether the interior carries can close.

No full interior carry graph is expanded in this work.

## 2. Equality forces every edge to be tight

The upper potential $P_U$ gives, on every endpoint transition $u\to v$,

```math
\rho(u,v)=1-2\delta+P_U(u)-P_U(v)\ge0. \qquad\text{(1)}
```

For a closed walk of period $p$ and growth $g$,

```math
\sum\rho=p-2g. \qquad\text{(2)}
```

When $g=p/2$, the right side is zero. Every summand is nonnegative, so
every edge used by the walk must have $\rho=0$. Conversely, a closed
walk using only zero-cost edges has $p=2g$ by (2).

A closed walk cannot use an edge between different strongly connected
components: its return path would put the endpoints in the same
component. Thus only zero-cost edges lying within cyclic components
need be retained. Thirteen zero-cost transient edges are discarded;
the seventeen recurrent labelled edges are listed below.

## 3. The two recurrent components

Name the eight-state component as follows:

```math
\begin{array}{llll}
A=(0,1),&B=(1,1),&C=(1,2),&D=(2,3),\\
E=(3,4),&F=(4,1),&G=(5,1),&H=(5,5).
\end{array}
```

Coordinates are $(\text{last digit},\text{leading digit})$.
The transitions, with overflow bit $\delta$ and incoming high carry $h$,
are exactly:

| Source | Target | $\delta$ | Allowed $h$ |
| --- | --- | ---: | --- |
| A | B | 0 | 0 |
| A | C | 0 | 1 |
| B | D | 0 | 1 |
| C | E | 0 | 1 |
| D | H | 0 | 0 |
| D | G | 1 | 1 |
| E | B | 1 | 0 or 1 |
| F | H | 0 | 0 |
| F | G | 1 | 1 |
| G | A | 1 | 0 or 1 |
| H | F | 1 | 0 or 1 |

The three rows with two allowed carries account for fourteen labelled
edges in this component. Distinct carries have the same endpoint and
overflow transition, but must remain distinct for subsequent radial
carry analysis.

The second component has two states $J=(3,1)$ and $K=(4,5)$:

| Source | Target | $\delta$ | Allowed $h$ |
| --- | --- | ---: | --- |
| J | K | 0 | 1 |
| K | J | 1 | 0 or 1 |

Its overflow words are strictly alternating. The two-state subcycle
$F\to H\to F$ of the first component also supplies alternating words.

The source certificate retains the full zero-cost graph, including
transient edges, so completeness of this component decomposition can
be independently checked rather than inferred from a diagram.

## 4. Deriving the return-atom grammar

Consider a closed walk in the eight-state component.
If it avoids $A$, the only available recurrent subcycle is
$F\to H\to F$, hence its word is alternating. Otherwise rotate the
walk to start at $A$ and split it at successive returns to $A$.

Every such first-return excursion is forced to have four pieces:

1. From $A$ to $B$, either use $A\to B$ with word $0$, or
   $A\to C\to E\to B$ with word $001$. Write this as $0(01)^a$,
   where $a=0$ or $a=1$.
2. The edge $B\to D$ contributes $0$.
3. From $D$ to $G$, either take $D\to G$ directly, or travel through
   $D\to H\to F$, make any number of $F\to H\to F$ loops, and
   then take $F\to G$. These words are exactly $(01)^t1$, $t\ge0$.
4. The edge $G\to A$ contributes the final $1$.

Their concatenation is therefore

```math
\boxed{W(a,t)=0(01)^a\,0(01)^t\,11,
       \quad a\in\{0,1\},\ t\ge0.} \qquad\text{(3)}
```

Every permitted pair $(a,t)$ has a path in the displayed transition
table, so every concatenation in (3) gives a closed endpoint walk.
The preceding case analysis shows the converse. Cyclic rotation and
the alternating exception complete the claimed language equivalence.

The overflow-word grammar suppresses parallel high-carry choices only
for counting words. The transition table retains all those choices.
In particular, using a single representative carry for a parallel edge
would not be justified for an interior-carry search.

### 4.1 Unique parsing at the anchor

Within each atom, the only run of two or more consecutive ones is its
final run, of length two or three. Atoms are separated by a zero.
Thus a word anchored immediately after a return to $A$ splits uniquely
after each maximal run of at least two ones. The first part distinguishes
$a=0$ from $a=1$, and the number of intervening $01$ pairs determines
$t$. Different ordered atom lists therefore produce different anchored
words. A cyclic word may have several anchor positions; those rotations
are accounted for separately.

## 5. Exact period-twenty classification

An atom contributes half-length $2+a+t$. For a list of $m$ atoms, the
period-twenty constraint is

```math
\sum_{i=1}^m(2+a_i+t_i)=10,\qquad1\le m\le5. \qquad\text{(4)}
```

For one atom, the generating function in half-length is

```math
A(z)=\sum_{a=0}^1\sum_{t\ge0}z^{2+a+t}
    =\frac{z^2(1+z)}{1-z}. \qquad\text{(5)}
```

Nonempty ordered lists have generating function

```math
\frac{A(z)}{1-A(z)}
 =\frac{z^2+z^3}{1-z-z^2-z^3}. \qquad\text{(6)}
```

For a fixed number $m$ of atoms, choose the $r$ positions with $a_i=1$
and distribute the remaining $10-2m-r$ units among the nonnegative
$t_i$. This gives

```math
\#_m=\sum_{r=0}^{\min(m,10-2m)}
 \binom mr\binom{9-m-r}{m-1}. \qquad\text{(7)}
```

The exact counts are:

| Number of atoms | Anchored words |
| ---: | ---: |
| 1 | 2 |
| 2 | 24 |
| 3 | 66 |
| 4 | 32 |
| 5 | 1 |
| Total | 125 |

All cyclic rotations of these 125 words give 884 distinct nonalternating
words. Adding the two alternating words yields 886. These are exactly
the previously found endpoint survivors, now generated from the grammar
without scanning all $\binom{20}{10}$ words.

### 5.1 Primitive overflow periods and bulk alignment

The 886 words form 48 classes under unrestricted cyclic rotation.
The base-six bulk sequence $(1,2,4,3)^5$ must retain its relative phase,
so only rotations by multiples of four identify cases in the one-run
search. That gives the following exact accounting:

| Primitive overflow-word period | Unrestricted cyclic classes | Original words | Bulk-aligned representatives |
| ---: | ---: | ---: | ---: |
| 20 | 42 | 840 | 168 |
| 10 | 4 | 40 | 8 |
| 4 | 1 | 4 | 4 |
| 2 | 1 | 2 | 2 |
| Total | 48 | 886 | 182 |

The alignment factor is four for primitive period twenty, two for
period ten, four for period four, and two for period two. It follows
from the subgroup generated by rotation by four in each cyclic word.

A smaller primitive overflow-word period does **not** imply a smaller
full digit-family period. For example, an alternating overflow pattern
may coexist with digit/carry data of primitive period twenty. The
period-four, period-eight, and period-twelve one-run exclusions cannot
be used to discard these shorter overflow words. All 182 representatives
remain available for future interior analysis.

## 6. Recovering the full first radial layer

The compression is lossless at the first radial layer if all allowed
high carries in the table are retained. Given a closed critical endpoint
walk $`(x_i,y_i)`$ with high-carry labels $h_i'$, define

```math
c_i'=\left\lfloor\frac{x_i+y_i}{6}\right\rfloor,
\qquad O_i=x_i+y_i+h_i'-6\delta_i. \qquad\text{(8)}
```

The initial exterior state of the radial automaton has incoming low
carry zero, outgoing high carry $\delta_i$, and leading buffers one.
Equation (3) of the endpoint construction gives exactly

```math
x_{i+1}=x_i+y_i-6c_i',\qquad
y_{i+1}=O_i\quad\text{when }\delta_i=0.
```

When $\delta_i=1$, the next leading digit is one and $O_i$ is the next
radial buffer for phase $i+1$. Since all $y_i$ are positive, the canonical
leading-digit condition holds. Conversely, every first-layer radial edge
supplies such an endpoint walk and the same high-carry labels.

The mismatch bit at phase $i$ is simply $`[x_i\ne y_i]`$. Thus (8), the
critical transition table, and the atom grammar can initialize an exact
interior search without changing its mathematical language. This work
does not expand those interior states or infer closure from an endpoint
path.

## 7. Artifacts and independent validation

The implementation is
[`exterior_equality.py`](../lychrelf/exterior_equality.py).
The artifact
[`exterior_equality_language.json`](../results/exterior_equality_language.json)
contains the full potential and zero-cost graph, both recurrent
components, all 125 anchored words with their atom lists, and an explicit
atom/rotation witness for every nonalternating bulk-aligned representative.

The independent validator imports no generator code. It reconstructs
the endpoint graph from integer column equations, verifies reduced
costs, identifies recurrent edges by separate breadth-first reachability,
and directly enumerates all twenty-step closed words in the critical
graph. That word set is compared with the grammar, the counting formula,
and every saved representative witness. The audit record is
[`exterior_equality_language_validation.json`](../results/exterior_equality_language_validation.json).

Tests compare the grammar with every endpoint overflow word at even
periods through twelve. They also reconstruct every labelled first-layer
radial edge from critical walks at periods four and eight, checking exact
agreement of target carries, buffers, digits, and mismatch masks. This
specifically verifies that parallel high-carry choices were retained.

```bash
python3 scripts/classify_exterior_equality.py
python3 scripts/validate_exterior_equality.py
python3 -m unittest tests.test_exterior_equality
```

The completed result is an exact structural simplification of the
endpoint problem. It leaves interior closure undecided. The subsequent
[block-lift induction](exterior-block-period-twenty.md) uses larger digit
blocks and complementary-tail insertion to exclude period twenty at
every finite boundary width.
