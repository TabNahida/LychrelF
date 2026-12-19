# Fixed temporal carry constraints exclude the first binary periodic targets

## 1. Result

**There is no binary fixed-boundary returning family with temporal period
and total digit growth $(p,g)=(8,6)$ or $(10,6)$.** The statement allows
arbitrary finite exterior boundaries, arbitrary outer word periods, and
arbitrary centers or additional inner growing regions. More generally,
it applies whenever the outer digits in every phase stabilize, at each
fixed radial depth, as the family parameter tends to infinity.

The proof is a complete finite-state calculation of all digit and carry
constraints over the entire temporal period, followed radially inward.
Its graph closes without a radial-width cutoff. Every reachable graph
for these cases is acyclic.

A sharper finite statement explains the contradiction:

- An eight-step binary trajectory with length increase six cannot have
  its first seven and last seven digits simultaneously unchanged, when
  every phase has at least fourteen digits.
- A ten-step binary trajectory with length increase six cannot have
  its first nine and last nine digits simultaneously unchanged, when
  every phase has at least eighteen digits.

These statements require only matching exterior blocks between the
initial and final phases. They impose no return condition on the center.
The length qualifications keep the two radial blocks disjoint; a growing
family eventually satisfies them.

This eliminates the two first targets left by the
[minimum-growth theorem](binary-minimum-growth-boundaries.md). In
particular, a binary return with nonconstant outer interiors of period
dividing three cannot add exactly one three-digit block to each side.
That corollary uses the earlier certified growth bounds as well as the
present result; it does not exclude returns adding two or more blocks.

## 2. Why a complete temporal constraint changes the problem

The earlier exterior/bulk products synchronized overflow bits but allowed
arbitrary temporal closed walks. They remain nonempty at every exterior
width: both surviving binary bulk components can follow a twelve-step
alternating overflow word. Widening that unrestricted product cannot
exclude either component.

Here the temporal period and total growth are fixed first. A radial
state stores the carry data for **all** temporal phases. Advancing one
radial layer enforces a complete temporal cycle of digit equations.
An arbitrarily wide boundary would therefore require arbitrarily long
paths in one finite graph. A strict rank on every edge excludes all such
widths at once.

No search over center words is necessary in the present cases: the
exterior equations already become inconsistent before a center can
affect the result. Center carries are allowed every bit value throughout
the construction, so their omission weakens the constraint and cannot
create a false exclusion.

## 3. Exact radial digit equations

Fix a temporal overflow word $\delta_0,\ldots,\delta_{p-1}$, with
indices $t$ taken modulo $p$. At radial depth $j$, let

$$
a_t(j)=\text{the low-side digit},\qquad
z_t(j)=\text{the high-side digit}.
$$

Both are indexed from the outside toward the middle. Carries run in
opposite radial directions. Let $c_t(j)$ enter low column $j$ from the
outside, and let $d_t(j)$ leave high column $j$ toward the outside.
Writing $s_t(j)=a_t(j)+z_t(j)$ gives

$$
\begin{aligned}
a_{t+1}(j)&=s_t(j)+c_t(j)-2c_t(j+1),\\
h_t(j)&=s_t(j)+d_t(j+1)-2d_t(j),
\end{aligned}                                                    \tag{1}
$$

where $h_t(j)$ is the high output digit before inserting a possible
new leading digit. Every digit and carry in (1) is a bit. The high-side
position shifts exactly when the numeral overflows:

$$
z_{t+1}(j+\delta_t)=h_t(j).                                     \tag{2}
$$

When $\delta_t=1$, the new leading digit is $z_{t+1}(0)=1$.
Without overflow, (2) constrains the high digit at the current layer.
With overflow, it constrains the high digit at the next layer. This
one-layer difference is the only extra memory the radial graph needs.

## 4. The finite radial state and every successor

At depth $j$, retain three bit vectors $(c,d,k)$, each indexed by $t$.
The first two are $c_t(j),d_t(j)$. At an overflowing phase, $k_t$ is
the already prescribed value of $z_{t+1}(j)$ from the preceding layer.
At a nonoverflowing phase set $k_t=0$ and do not use it.

For $j\ge1$ and $\delta_t=1$, the meaning of that memory is

$$
k_t=s_t(j-1)+d_t(j)-2d_t(j-1).                                 \tag{3}
$$

All masks in the artifact use bit $t$ for phase $t$; displayed overflow
lists are in increasing temporal order. A phase of the successor
calculation chooses $q_t=d_t(j+1)\in\{0,1\}$ and requires

$$
\begin{aligned}
a_{t+1}&=(a_t+z_t+c_t)\bmod2,\\
c'_t&=\left\lfloor(a_t+z_t+c_t)/2\right\rfloor,\\
h_t&=a_t+z_t+q_t-2d_t\in\{0,1\},\\
z_{t+1}&=\begin{cases}h_t,&\delta_t=0,\\k_t,&\delta_t=1,\end{cases}\\
d'_t&=q_t,\qquad
k'_t=\begin{cases}0,&\delta_t=0,\\h_t,&\delta_t=1.\end{cases}
\end{aligned}                                                    \tag{4}
$$

The digit pair $(a_t,z_t)$ has only four possible values. Starting from
each possible pair at $t=0$, traverse (4) for all $p$ phases and retain
only paths ending at the same pair. Each retained path is one radial
edge $(c,d,k)\to(c',d',k')$, labelled by its complete low and high digit
masks. Distinct labelled edges are retained even when their targets
coincide.

Equation (4) is both necessary and sufficient for a layer of the formal
exterior equations (1)--(2). It is not asserted sufficient for a complete
integer trajectory: a common center would additionally have to connect
the low and high carry streams. Necessity alone proves the exclusions.

### 4.1 Canonical initialization

Before the first layer,

$$
c_t(0)=0,\qquad d_t(0)=\delta_t,\qquad k_t(0)=\delta_t.          \tag{5}
$$

The low end has no incoming carry. The high outgoing carry is precisely
the numeral overflow. The memory in an overflowing phase represents
its new leading digit one. At this initial layer require $z_t(0)=1$
for every phase, because every binary numeral is canonical. Apply the
same transition equations (4), retaining only these leading-digit paths.
Their targets are exactly the possible depth-one radial states.

Subsequent layers have no leading-digit restriction. Breadth-first
closure from the initial targets records every reachable successor.
The theoretical state universe has size at most $2^{2p+g}$, since $k$
has only $g$ used bits. This bound establishes finiteness; the actual
reachable graphs are much smaller.

### 4.2 Why no carry consistency is lost

Each edge supplies both adjacent carry values at every column. The
target state becomes the source state for the next radial layer,
identifying the carries and shifted high digit between those layers.
Within a layer, the cyclic traversal identifies every digit at phase
$t+1$ with the next temporal phase's input. Thus joining edges imposes
all overlap equations in both directions.

For a true return family, digit stabilization is sufficient; no separate
assumption that the carries stabilize is needed. For every finite radial
width, choose a sufficiently large member of the family. Its actual
carry bits produce a path of that width. A finite acyclic graph has a
uniform maximum path length, contradicting these arbitrarily long paths.
Different family members may select different carry paths without
affecting this argument.

## 5. Complete overflow-word classification for the two targets

The leading binary digit is always one. If the last digit is $a_t(0)$,
the next last digit is $1-a_t(0)$. A phase whose last digit is one must
overflow, because the leading-column raw sum is already two. Therefore
any returning exterior cycle has even $p$, and one entire temporal
parity class has compulsory overflow. Its remaining $g-p/2$ overflows
can occur only in the other parity class.

For $p=8,g=6$, choose two of the four optional overflows. Up to temporal
rotation there are exactly two words: the two nonoverflow positions
are separated by two or by four steps. For $p=10,g=6$, there is exactly
one optional overflow, so all possibilities are rotations of one word.

The complete representatives and their closed radial graphs are:

| $p$ | $g$ | Overflow word in temporal order | Initial edges | Reachable states | Reachable edges | Maximum compatible exterior width |
| ---: | ---: | --- | ---: | ---: | ---: | ---: |
| 8 | 6 | `01011111` | 16 | 116 | 100 | 6 |
| 8 | 6 | `01110111` | 16 | 335 | 319 | 6 |
| 10 | 6 | `0101010111` | 32 | 253 | 269 | 8 |

The generator enumerates optional parity positions. The independent
validator instead enumerates all $2^p$ binary overflow words, tests both
possible compulsory parity classes, and checks equality of the complete
rotation-class sets. No representative or endpoint assignment is omitted.

## 6. Rank certificates and exact finite width bounds

Every recorded vertex is reachable from a canonical initial edge. Give
each initial target depth one, and define the depth of every subsequent
target as the maximum predecessor depth plus one. The saved ranks satisfy

$$
R(v)>R(u)\quad\text{for every radial edge }u\to v.               \tag{6}
$$

The validator independently checks every inequality. It also recomputes
the longest reachable depth using the saved strict ordering and confirms
that it equals every stored rank. Therefore the maxima 6, 6, and 8 are
exact for the formal exterior problem, not merely upper estimates.
The three rank distributions are:

| Overflow word | Number of vertices at successive longest depths |
| --- | --- |
| `01011111` | 16, 27, 41, 22, 6, 4 |
| `01110111` | 16, 73, 104, 77, 57, 8 |
| `0101010111` | 32, 3, 2, 56, 48, 64, 16, 32 |

An initialization edge represents the first radial digit pair. Each
ordinary edge represents one further pair. Hence a seven-column match
would require a depth-seven vertex in either eight-step graph, and a
nine-column match would require a depth-nine vertex in the ten-step
graph. Neither exists. This proves the finite statements and then the
all-boundary-width family exclusion.

The artifact also retains a maximal-width exterior cycle for each case.
For its phase blocks $(X_t,Y_t)$ and inward high carry $q_t$, the
independent validator checks directly

$$
\begin{aligned}
B_t&=X_t+R_m(Y_t),\\
S_t&=Y_t+R_m(X_t)+q_t,\\
\lfloor S_t/2^m\rfloor&=\delta_t,\\
X_{t+1}&=B_t\bmod2^m,\\
Y_{t+1}&=\lfloor S_t/2^{\delta_t}\rfloor.
\end{aligned}                                                    \tag{7}
$$

These 26 literal block steps confirm the radial indexing against the
original exterior-block arithmetic. They show that the finite bounds
are attained by formal exterior cycles. They do not assert a compatible
center or a numerical orbit for those witnesses.

## 7. A positive control and independent verification

For the alternating word `0101`, the reachable graph has ten states
and seven edges, including the recurrent state

$$
(c,d,k)=(10,5,10),
$$

where the integers are temporal bit masks. Its self-loop emits low mask
10 and high mask 5. Each temporal phase therefore has constant radial
tail digits, exactly as required by the earlier minimum-growth theorem.
This graph must remain cyclic; falsely rejecting all canonical initial
conditions would fail this control.

The independently certified ordinary family

$$
N_k=\operatorname{val}_2(101\,1^k\,101\,0^k\,000)
$$

satisfies four reverse-and-add steps $N_k\mapsto N_{k+1}$ with overflow
word `0101`. Direct integer checks for six selected $k$ values verify
24 full-number steps in the independent audit. Those checks supplement
the existing symbolic positive-family proof.

The [generator](../scripts/certify_binary_temporal_boundaries.py) uses
four-state temporal traversal. The
[independent validator](../scripts/validate_binary_temporal_boundaries.py)
imports no package code and instead chooses the entire low digit mask
$A$ first. Let $T(A)_t=A_{t+1}$. The low parity equation forces

$$
Z=T(A)\mathbin{\mathrm{xor}}A\mathbin{\mathrm{xor}}C.             \tag{8}
$$

The validator then checks all high equations and independently enumerates
their carry choices. This regenerates every labelled edge rather than
checking only selected paths. It reconstructs initialization, complete
reachability, graph closure, the ranks, and the maximal-width witnesses.

The [audit](../results/binary_temporal_boundaries_validation.json),
including the positive control, covers:

- 714 complete reachable states and 695 ordinary labelled edges;
- 68 canonical initialization edges;
- 376,240 whole low-mask choices in the independent enumeration;
- 688 strict rank inequalities in the three negative cases;
- 26 original exterior-block steps and 24 positive full-number steps.

Four [focused tests](../tests/test_binary_temporal_boundary.py) compare
both transition enumerators on arbitrary small carry states, reject
tampered ranks and shifted-high labels, retain the genuine alternating
self-loop, and check that a resource cap raises an explicit incomplete
outcome instead of reporting an exclusion.

## 8. Caps, rejected routes, and remaining questions

The experiment requests exactly $(p,g)=(8,6),(10,6)$ and the alternating
four-step positive control. It imposes a cap of 100,000 reachable states
per graph. Every requested graph closes below that cap; no truncated
frontier is used in a theorem. There is no radial-width cap, no exterior
digit sampling, and no center-word enumeration.

The first exploratory implementation used the same local equations and
found the finite graphs before the durable implementation was written.
Those observations were not treated as proof until every successor was
independently regenerated and every rank inequality checked. The previous
overflow-only product was deliberately not widened: its all-width
nonemptiness is already proved. The successful new constraint is exact
temporal closure, including the digit and carry identifications.

Combining this result with the earlier balanced period-three bounds,
the first still-open two-copy targets have total growth $12$ and periods
$16,18,20,22$. This document performs no graph exploration or exclusion
for them. More general temporal periods, nonstabilizing exterior behavior,
and arbitrary Lychrel trajectories remain outside the present result.

All data are saved in the
[complete certificate](../results/binary_temporal_boundaries.json).
Reproduction:

```bash
python3 scripts/certify_binary_temporal_boundaries.py
python3 scripts/validate_binary_temporal_boundaries.py
python3 -m unittest tests.test_binary_temporal_boundary -v
```

The advance is an exact all-boundary-width obstruction for both first
remaining binary targets. It is not a new positive nonconstant family
or a classification of all binary Lychrel numbers.
