# All-width finite exterior returns and the limit of graph emptiness

**English** · [简体中文](binary-buffer-return.zh-CN.md) · [Topic index](topics.md)

## 1. Main result

The binary normalized overflow language remaining after the
[three-cluster theorem](binary-three-cluster-normal-form.md) is

```math
DADADD\,A^{c_0}\;DADADD\,A^{c_1}\cdots,
\qquad A=01,\quad D=11,\quad c_i\ge4.
```

Here letters denote pairs of overflow indicators, not numeral digits.
The [zero-buffer barrier](binary-zero-buffer-barrier.md) provides a
conditional lower bound on a gap when the first cluster has long zero
buffers. The present result identifies a structural limitation of the
finite exterior model itself.

**Finite return theorem.** For every width $w\ge7$, put $B=2^w$ and
$S_w=(6,3B/4)$, using low-block and ordinary high-block coordinates.
The arbitrary-carry width-$`w`$ exterior relation has a closed walk at
$S_w$ with pair word

```math
DADADD\,A^c\qquad\text{for every }c\ge2w-8.\qquad\text{(1)}
```

Consequently, the normalized recurrent exterior graph is nonempty at
**every finite width**. This remains true for the existing complete
projection-and-SCC pruning scheme. Increasing its width or candidate cap
cannot produce an empty graph that excludes the arbitrary-gap language.
This is an all-width constructive theorem, not a claim based on the
observed growth of the old width-19 frontier.

The conclusion applies to the specified local relation, which permits
either incoming high carry at each raw addition. It does not apply to
every conceivable strengthened carry model. No actual integer cycle,
single compatible recurrent infinite trajectory, or Lychrel number is
constructed. The closed walks have return times growing with width;
Section 6 explains why their limit can lose recurrence altogether.

## 2. Coordinates and exact projection of finite shadows

At width $w$, write a local state as $(X,Y)$, where $X$ is the low block
and $Y$ is the high block in ordinary most-significant-first notation.
The exact local addition, for incoming carry $`h\in\{0,1\}`$, is

```math
\begin{aligned}
L&=X+R_w(Y),& H&=Y+R_w(X)+h,\\
\delta&=[H\ge B],&
(X',Y')&=(L\bmod B,\lfloor H/2^\delta\rfloor).
\end{aligned}\qquad\text{(2)}
```

Use the positive finite radial shadow from the prior theorem:

```math
F(a)=\sum_{i\ge0}a_i2^{-i-1},\qquad
x'=x+z,\quad \delta=[F(x)+F(z)\ge1],\quad
F(z')=\frac{F(x)+F(z)}{2^\delta}.\qquad\text{(3)}
```

All fractions use their terminating binary expansions. Its width-$`w`$
projection is

```math
\pi_w(x,z)=(x\bmod B,R_w(z\bmod B)).\qquad\text{(4)}
```

**Projection lemma.** Every shadow step (3) projects to a valid local
step (2), with the particular incoming carry

```math
h=\left\lfloor F(\lfloor x/B\rfloor)
                +F(\lfloor z/B\rfloor)\right\rfloor.\qquad\text{(5)}
```

For the proof, decompose the radial values into their first $w$ digits
and their tails:

```math
BF(x)=R_w(x\bmod B)+\epsilon_x,\qquad
BF(z)=R_w(z\bmod B)+\epsilon_z,
```

where $`0\le\epsilon_x,\epsilon_z<1`$ are the two tail fractions in (5).
Writing $`\epsilon_x+\epsilon_z=h+\theta`$, $`0\le\theta<1`$, gives the
integer high sum $H$ in (2), plus a fractional part $\theta$. The
overflow threshold $B$ is integral, so that fraction cannot alter the
overflow. Also

```math
\left\lfloor\frac{H+\theta}{2^\delta}\right\rfloor
 =\left\lfloor\frac H{2^\delta}\right\rfloor.
```

The low projection is simply $(x+z)\bmod B$. This proves the lemma for
arbitrary finite shadow word lengths, even when many nonzero digits lie
beyond the retained width. Unlike the zero-buffer coupling lemma, this
statement chooses a carry from known formal tails; it does not claim
agreement for every arbitrary middle carry.

## 3. Reaching an ordinary-pair loop at every width

The frozen positive-shadow result proves that the trajectory starting
at $(6,3)$ has pair word $DADADD A^\infty$. After the six-pair prefix
and three additional $A$ pairs, it reaches

```math
U_8=(48960,765).
```

For all $r\ge4$, it then follows

```math
U_r=(2^{r-2}Z_r,Z_r)
 \xrightarrow{A} V_r=(2^{r-1}Z_r,Z_r)
 \xrightarrow{A} U_{r+1},\qquad Z_r=3(2^r-1).\qquad\text{(6)}
```

These are exact all-index word identities, already independently checked
and reviewed. The new validator rechecks their frozen symbolic and
finite-prefix certificates rather than inferring (6) from samples.

For $w\ge7$, follow this shadow to $V_{w+1}$. The number of ordinary
pairs after the six-pair prefix is

```math
3+2((w+1)-8)+1=2w-10.\qquad\text{(7)}
```

The total number of raw additions is therefore $4w-8$. At that point

```math
V_{w+1}=\bigl(B(6B-3),6B-3\bigr).\qquad\text{(8)}
```

Its low projection is zero, while its high radial projection is $B-3$.
The width-$`w`$ word for $B-3$ is $1^{w-2}01$, whose reversal has value
$3B/4-1$. Thus

```math
\pi_w(V_{w+1})=K_w:=(0,3B/4-1).\qquad\text{(9)}
```

By the projection lemma, every preceding shadow step is a valid local
step with the same overflow. This gives a path from $S_w$ to $K_w$
labelled $DADADD A^{2w-10}$ for every width in the theorem's domain.

## 4. An exact loop, reset, and return

Put $J_w=(0,3B/4)$. Three short local identities complete the construction:

```math
\begin{aligned}
K_w&\xrightarrow{A}K_w &&\text{with raw carries }(1,0),\\
K_w&\xrightarrow{A}J_w &&\text{with raw carries }(1,1),\\
J_w&\xrightarrow{A}S_w &&\text{with raw carries }(0,0).
\end{aligned}\qquad\text{(10)}
```

Here is the full arithmetic. Since $R_w(3B/4-1)=B-3$, the first step
from $K_w$, with carry one, is the nonoverflow

```math
K_w\longmapsto (B-3,3B/4).
```

For the second step use $R_w(B-3)=3B/4-1$ and $R_w(3B/4)=3$. The low
sum is $B$, hence zero modulo $B$. With incoming carry $`e\in\{0,1\}`$,
the high sum is $3B/2-1+e$, which overflows. Because $B$ is divisible
by four,

```math
\left\lfloor\frac{3B/2-1+e}{2}\right\rfloor
 =3B/4-1+e.
```

This is $K_w$ for $e=0$ and $J_w$ for $e=1$. Finally, from $J_w$ with
carry zero, the first addition gives $(3,3B/4)$ without overflow. A
second carry-zero step gives low sum $6$ and high sum $3B/2$, yielding
$S_w$ with overflow. All these inequalities hold throughout $w\ge7$.

Insert $k\ge0$ self-loops at $K_w$, then use the reset and recovery.
Combining (7) and (10) gives the gap

```math
c=(2w-10)+k+2=2w-8+k,
```

which proves (1) for every permitted width and every larger gap. The
constructed closed walk has $6+c=2w-2+k$ pairs, or $4w-4+2k$ raw steps.
The construction does not claim this is the shortest possible return.

The mechanism is specific: after the positive shadow has moved its
nonzero low word beyond the retained width, an allowed carry at the
interior boundary can reset the finite high block. Choosing such a carry
is legal in the local overapproximation. No claim that an actual evolving
middle can supply this whole carry sequence is made.

## 5. Why these walks survive the existing lifts

The product automaton for $DADADD A^{\ge4}$ has mandatory control steps
for the prefix and first required gap letters, followed by an $A$ loop
and a return to the first-cluster control node. For $w\ge7$, the gap in
(1) is at least six, so the constructed walk is accepted by this
normalized automaton. It is also accepted by the older unrestricted
positive-gap $(1,1,2)$ control graph.

Every vertex and edge on this closed walk belongs to a strongly connected
component containing cluster starts. It is not a pure unfinished-gap
component. Therefore the graph's acceptance condition retains it.

Projection of a width-$`w`$ local step to a narrower width preserves the
overflow, inducing an allowed incoming carry at that narrower boundary.
Thus the complete width-$`w`$ closed walk projects to an accepted closed
walk at every preceding width. Inductively, every projected vertex and
edge survives the previous SCC pruning and every required one-bit
extension remains among the lift candidates. Filtering new edges by
retained projected edges cannot remove this closed walk either.

Hence the actual complete lift procedure, not merely an unpruned full
state space, contains a recurrent cluster cycle at every finite width.
The same argument applies to the equivalent all-positive-gap macro
closure: it contains an $S_w$-to-$`S_w`$ supermacro edge for each gap in
(1). This proves a limitation of the current proof strategy. It does
not imply that stronger models with additional interior compatibility
conditions must remain nonempty.

## 6. Return-time escape and the missing compactness argument

One might try to infer an infinite recurrent trajectory from a recurrent
cycle at every width. The quantifiers do not permit that conclusion.
The construction supplies a cycle for each $w$, with its gap chosen as
a function of $w$. It does not supply a fixed finite gap that works at
all widths, or a coherent sequence of finite returning segments.

The zero-buffer barrier gives a quantitative check. Its local coupling
argument uses only (2) with arbitrary incoming carries, so it also applies
to a local closed walk starting at $S_w$. For $w\ge16$, any normalized
one-segment return there has gap at least

```math
\max\left(4,\left\lfloor\frac{w-14}{2}\right\rfloor\right).\qquad\text{(11)}
```

Indeed, (2) projects to every smaller retained width, and the barrier's
zero guards force the same initial ordinary pairs for every choice of
the successive carries. Repeating a putative shorter return would put
its next $D$ inside this forced $A$ prefix, a contradiction.

Together with (1), the shortest such gap in the full local relation,
when denoted $c_{\min}(w)$, satisfies the sufficient bounds

```math
\max\left(4,\left\lfloor\frac{w-14}{2}\right\rfloor\right)
 \le c_{\min}(w)\le2w-8,\qquad w\ge16.\qquad\text{(12)}
```

Thus return times from the coherent zero-buffer start really do escape
to infinity as precision increases. No one fixed gap can certify an
all-width return from that start.

There is also an explicit limit. For every fixed finite time window,
choose $w$ so large that the reset occurs after the window. The projected
walk in that window then follows the positive shadow exactly. Its
limiting overflow sequence is

```math
DADADD A^\infty,
```

which never completes even its first following gap. The property
"cluster starts recur infinitely often" is lost in this limit. This is
why nonempty finite recurrent graphs do not by themselves give the
recurrence required by the target language.

As a bounded control, shortest returns from $S_w$ within the already-saved
graphs were recomputed without extending any frontier:

| Saved width | Targets after the six-pair prefix | Shortest recorded gap |
| ---: | ---: | ---: |
| 15 | 11 | 6 |
| 16 | 11 | 6 |
| 17 | 11 | 7 |
| 18 | 11 | 9 |
| 19 | 11 | 11 |

These values describe those saved graphs. They are not extrapolated to
larger widths or used to prove (12). In particular, the simple explicit
upper bound is deliberately not asserted to be optimal.

## 7. A separate counterexample to finite-graph depth increase

The all-width construction uses starts with zeroes throughout the known
width, so its depth is censored by the current precision. A separate
control refutes a stronger proposed finite-graph argument: that each
normalized return must strictly increase a finite, already-visible
zero-buffer depth.

For a width-$`w`$ block state, define its known depth by

```math
d_w(X,Y)=\min\bigl(w,v_2(X-6),v_2(R_w(Y)-3)\bigr),\qquad\text{(13)}
```

where a zero difference contributes $+\infty$. Bitwise XOR gives the
same first differing bit and is used in one implementation.

At width 19, the retained state

```math
S=(16134,394224),\qquad R_{19}(394224)=32259
```

has exact depth eight: $16134-6=63\cdot2^8$, while
$32259-3=63\cdot2^9$. The following local cycle returns to exactly the
same state with word $DADADD A^7$:

| Source low | Source high | Pair | Raw carry pair | Target low | Target high |
| ---: | ---: | --- | --- | ---: | ---: |
| 16,134 | 394,224 | D | 00 | 96,786 | 296,424 |
| 96,786 | 296,424 | A | 10 | 4,022 | 444,447 |
| 4,022 | 444,447 | D | 00 | 487,190 | 308,759 |
| 487,190 | 308,759 | A | 10 | 413,822 | 522,269 |
| 413,822 | 522,269 | D | 01 | 324,346 | 390,205 |
| 324,346 | 390,205 | D | 00 | 109,544 | 390,234 |
| 109,544 | 390,234 | A | 10 | 230,352 | 390,268 |
| 230,352 | 390,268 | A | 10 | 262,048 | 390,144 |
| 262,048 | 390,144 | A | 01 | 524,096 | 390,144 |
| 524,096 | 390,144 | A | 10 | 576 | 391,680 |
| 576 | 391,680 | A | 00 | 1,728 | 391,296 |
| 1,728 | 391,296 | A | 00 | 7,680 | 393,600 |
| 7,680 | 393,600 | A | 00 | 16,134 | 394,224 |

Every row is checked directly from (2), including its middle raw state
and both overflows. The saved product-control vertices and edges are
also verified. Repeating this finite local cycle keeps every first-cluster
start at depth eight. Thus strict depth increase, or eventual departure
from depth eight, does not follow from this width-19 recurrent graph.

Discovery checked all 124 retained depth-eight first-cluster states for
one-segment self-returns with gaps 4, 5, 6, and 7. The first three gaps
gave no such returns; gap 7 gave five. The original probe limit was gap
8, but discovery stopped after finding these gap-7 witnesses. These
negative controls concern only those sources and one-segment self-returns
in the saved graph. They are not exclusions of the corresponding global
fixed-gap languages, longer temporal cycles, or other buffer depths.

This example does not extend the width-19 graph and does not prove that
its cycle survives width 20. Nor does it refute increasing depth along
actual integer trajectories, whose middles must generate compatible
carries. Its exact role is to rule out the proposed finite-graph inference.

## 8. Preserved controls, implementation, and next structural target

The earlier doubled-palindrome congruence remains a failed finite-graph
invariant; nothing here assumes it. The immediate-palindrome examples
$n_m=3\cdot2^{2m-2}+6$ also remain decisive: they have the zero-buffer
endpoint pattern but produce the palindrome $9(2^{2m-3}+1)$ after one
addition. Neither the positive shadow nor the local returns are
nonpalindromicity certificates.

The new certificate records 90 sample closed walks: all widths 7 through
32, followed by 40, 64, 128, and 256, each with 0, 1, and 3 inserted
$K_w$ loops. These are implementation controls for the all-width proof,
not its basis. An independent validator uses separate scalar arithmetic
and additionally checks all 12,288 shadow projections for widths 1
through 6, low words 0 through 63, and odd high radial words 1 through
63. Both incoming carries occur. It rechecks the frozen all-index shadow
identities, verifies the reset algebra, replays the finite-depth cycle,
and independently reconstructs the bounded graph controls.

The new source and evidence are isolated under the `binary_buffer_return`
prefix. The old candidate cap and width frontier are unchanged; the
saved width-19 graph is read only. Source hashes bind the new package and
the exact frozen dependencies.

```bash
python3 scripts/certify_binary_buffer_return.py
python3 scripts/validate_binary_buffer_return.py
python3 -m unittest tests.test_binary_buffer_return
```

The artifacts are `results/binary_buffer_return_certificate.json` and
`results/binary_buffer_return_validation.json`. This proof package is not
a proof-assistant formalization.

The useful next target is an interior compatibility condition or a
uniform recurrence argument that the independent-carry exterior relation
forgets. A successful exclusion must prevent the reset carries from
being supplied indefinitely by one evolving finite middle, or control
recurrence in a way that survives increasing precision. Another possible
route is a separate invariant for starts with bounded zero-buffer depth;
the explicit depth-eight cycle shows why the current finite relation alone
does not provide it.
