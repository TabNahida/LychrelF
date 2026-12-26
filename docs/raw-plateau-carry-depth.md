# A bounded carry window from six consecutive raw plateau predecessors

**English** · [简体中文](raw-plateau-carry-depth.zh-CN.md) · [Topic index](topics.md)

## 1. The result and its scope

In base 1634, a last-digit-one word with compressed endpoint pair
$(1630,1)$ and **six consecutive raw plateau predecessors** has a
uniform bound on the inner depth needed to determine its boundary-driving
carry. If there is a noncritical inner opposite sum, the first one has
depth at most 13. An entirely critical interior instead has carry zero;
such an interior can only occur at compressed width at most 28 in this
class. The statement holds at every width, because it follows from a
complete finite prefix graph, not a bounded search through word lengths.

The complete depth-six graph has 72 states and 70 edges. It is acyclic
and its longest directed path contains 12 edges. The graph is not trimmed
by finite-word acceptance, so the bound need not be sharp.

There is also an explicit obstruction to a simpler argument: for every
even base $b\ge6$, one raw plateau predecessor permits arbitrarily deep
carry decisions, including either carry value. Thus one predecessor and
the near-mirror digit relation alone cannot justify a bounded window.

These are image-language results. Six predecessors do not mean that a
word occurs on the particular `021` trajectory. Conversely, the identity
$F_b(01)=021$ implies that every continuing `021` orbit state at input
step $t\ge5$ has six such predecessors. The base-1634 theorem therefore
applies to those orbit states when their compressed endpoints are
$(1630,1)$. It does not prove that the trajectory continues forever, that
all its future carry decisions have the observed depth at most two, or
that the truncated boundary state updates autonomously.

No trajectory steps were added. The existing base-1634 cap remains 8190.

## 2. Raw words, plateau images, and their exact recognizers

Throughout this section, assume $b\ge3$. Digits below are least
significant first. Leading zeros and word widths are retained.
For a width-$`n`$ word $W$, define the raw two-stage map by

```math
Z=W+bR_n(W)+b-1-b^n,\qquad
F_b(W)=Z+R_{n+1}(Z)+1.\qquad\text{(1)}
```

Both intermediate values must fit the indicated width $n+1$. No output
padding is removed. Let $\mathcal P_0$ be all nonempty fixed-width words
whose least significant digit is one, and define

```math
\mathcal P_{k+1}=\{F_b(W):W\in\mathcal P_k,
                         \ F_b(W)\equiv1\pmod b\}.\qquad\text{(2)}
```

Each predecessor in (2) has exactly one fewer digit. These languages are
different from the padding-saturated normalized image languages $L_k$
in [Repeated core images](repeated-core-image-languages.md). In particular, no
arbitrary padding can be inserted between consecutive predecessors.

For a last-one word $W=bV+1$, the raw map always satisfies its domain
conditions. A continuing step is exactly

```math
H=V+R_m(V)+1<b^m,\qquad
F_b(W)=b(H+R_m(H))+1,\quad |V|=m.\qquad\text{(3)}
```

Thus (2) describes genuine consecutive last-one plateau maps, not a
formal relaxation of their arithmetic.

The restriction $b\ge3$ matters for the domain assertion: at $b=2$,
the width-one word $W=1$ gives $Z=2$ and $F_2(W)=4$, which does not
fit the required output width two. The implementation excludes that
base from these raw plateau recognizers.

### 2.1 The first raw image

Put $`C=(b-1-W_0,\ldots,b-1-W_{n-1},0)`$, with its padded highest
digit fixed to zero. The complement construction of (1) is

```math
T=C+R_{n+1}(C)+1,\qquad Z=(b^{n+1}-1)-T,
\qquad F_b(W)=Z+R_{n+1}(Z)+1.\qquad\text{(4)}
```

Both incremented additions have initial carry one and final carry zero.
When folded from the two ends, the second-layer carry state starts at
$(\alpha,\beta)=(1,0)$. The first-layer subset initially contains only
$`(c_L,c_R)=(1,0)`$, encoded by the bit mask $`2^{2c_L+c_R}=4`$.
This is the **unsaturated mask 4**, not the even-base saturated mask 15.

The first output low digit is explicitly forced to one. If $S$ is the
sum of the two outer digits of $Z$, and $`A,B\in\{0,1\}`$ are the next
second carries, then

```math
1=S+1-bA,\qquad h=S+B.\qquad\text{(5)}
```

Since $h$ is a digit, (5) forces $A=0$, $S=0$, and $`h=B\in\{0,1\}`$.
Both outer digits of $Z$ are therefore zero, and both outer digits of
$T$ are $b-1$. If $P$ is the corresponding pair sum of $C$ and $u,v$
are the inner first carries, then

```math
P+1-bu=b-1,\qquad P+v=b-1.\qquad\text{(6)}
```

Consequently $P=b-2$, $u=0$, $v=1$. The padded high digit of $C$ is
zero, so its low digit is $b-2$, precisely the original input digit one.
This proves that the unsaturated recognizer, restricted to first low
digit one, enforces both the true raw padding boundary and the required
last-one predecessor. It is not merely a necessary carry test.

For subsequent pairs, arbitrary legal splits of a first-layer pair sum
are independent. Given output pair $(l,h)$ and old second carries
$(\alpha,\beta)$, enumerate bits $A,B$ satisfying

```math
S=l-\alpha+bA,\qquad h=S+B-b\beta,\quad 0\le S\le2b-2.\qquad\text{(7)}
```

For each old first carry pair $`(c_L,c_R)`$ in the mask and new pair
$(u,v)$, solve

```math
2P=2(b-1)-c_L-v+b(u+c_R)-S.\qquad\text{(8)}
```

The numerator must be even; $P$ must lie in $`[0,2b-2]`$; and both
$P+c_L-bu$ and $P+v-bc_R$ must be digits. Retain every resulting
$(u,v)$. This gives the exact interior transition, with no predecessor
width bound.

At an empty center, both additions' carry boundaries must agree. At
an output center digit $e$, first solve

```math
z=(e-\alpha+b\beta)/2,\qquad
x=(b-1-z-c_L+bc_R)/2.\qquad\text{(9)}
```

Both $z$ and $x$ must be integer digits for some surviving first carry
pair. These are the exact center conditions for both parities. The
separate initial sentinel rejects a one-digit image.

### 2.2 Composing another raw predecessor

The folded transducer for $\mathcal P_{k+1}$ consumes the output of (1)
while checking its predecessor against the recognizer for
$\mathcal P_k$. Its initial raw subset is exactly $`\{\mathrm{None}\}`$;
there is no padding-state closure. The first output low digit is again
forced to one. The second-addition carries $(\alpha,\beta)$ are shared
by all surviving paths. Equation (7) determines their next values and
the required pair sum $S$ of $Z$.

At the first raw pair, if $x$ is the low digit of the predecessor and
$`r\in\{0,1\}`$ is its high-side first carry, the outer digits of $Z$
satisfy

```math
a=\lfloor(x+b-1)/b\rfloor,\quad z_l=x+b-1-ba,
\quad z_h=x+r-1.\qquad\text{(10)}
```

Keep every legal choice with $`z_l+z_h=S`$. The new raw state is
$(x,a,r,q_0)$, where $q_0$ is the predecessor recognizer's initial
sentinel. The digit $x$ is delayed because the predecessor has one
fewer digit than the output; its matching high digit is encountered
one folded layer later.

For an interior raw state $(x_{\mathrm{old}},a,r,q)$, choose a matching
predecessor high digit $y$ and require that its recognizer accepts the
pair transition $(x_{\mathrm{old}},y,q)\mapsto q'$. For new first carries
$`A_1,B_1\in\{0,1\}`$, the next low digit $x$ must satisfy

```math
2(x+y)=S-a-B_1+b(A_1+r),\qquad\text{(11)}
```

with legal $x$ and legal intermediate digits

```math
z_l=x+y+a-bA_1,\qquad z_h=x+y+B_1-br.\qquad\text{(12)}
```

Each such choice gives the raw target $`(x,A_1,B_1,q')`$. The recognizer
retains their exact set. This delayed-digit construction preserves all
possible predecessor words, including their center constraints.

At an empty output center, require $\alpha=\beta$, equal first carries
$a=r$, and predecessor acceptance of the delayed digit as its center.
At a digit output center $e$, finish the delayed predecessor pair using
$y$, require predecessor empty-center acceptance, and impose

```math
z_{\mathrm{mid}}=2y+a-br\in[0,b-1],\qquad
e=2z_{\mathrm{mid}}+\alpha-b\beta.\qquad\text{(13)}
```

These rules prove exactness inductively in $k$. They also explain why
the existing interior transducer can be reused while its normalized
initial padding closure must be replaced.

As a separate finite check of this derivation,
[`review_raw_plateau_images.py`](../scripts/review_raw_plateau_images.py)
compares the recognizers with scalar integer applications of (1):
29,079 low-one target words, bases 3 and 6, predecessor depths 1 through
3, and output widths 2 through 6. Both center parities and all inputs
of each required smaller width are included. No normalization is used.

## 3. One raw predecessor still permits unbounded decision depth

Let $b\ge6$ be even, $q=b/2$, $k\ge0$, and $`d\in\{0,1\}`$. A list
power below means repetition of the complete displayed block. Define
the least-first predecessor

```math
P_{k,d}=[1,0]\,[2,0]^k\,[2d,q,b-1]\,
                      [b-3,b-1]^k\,[b-3].\qquad\text{(14)}
```

It has width $6+4k$ and least digit one. Define the current word
$W_{k,d}$ by its folded low/high pairs

```math
[(1,1),(b-4,b-4)]\,
  [(3,3),(b-4,b-4)]^k\,
  \begin{cases}[(0,b-1)],&d=0,\\{}[(4,3)],&d=1,\end{cases}\qquad\text{(15)}
```

and a single center digit $d+1$. Thus its width is $7+4k$. Expanding
the pairs means listing their low digits, the center, and then the high
digits in reverse pair order.

**Constructive identity.** For all these parameters,

```math
F_b(P_{k,d})=W_{k,d}.\qquad\text{(16)}
```

Both words end in one and no padding is removed. One way to verify
(16) symbolically is to use (4). The folded pairs of the padded
complement of (14) are

```math
[(b-2,0),(b-1,2)]\,
  [(b-3,0),(b-1,2)]^k\,
  [(b-1-2d,0)],\qquad\text{(17)}
```

with center $q-1$. Their sums are respectively $b-2,b+1$, the
repeating pair $b-3,b+1$, and the final sum $b-1-2d$. These are actual
digit splits, not just existence assertions about pair sums.

For completeness, the carry-subset calculation through the output
pairs is as follows. The tuple denotes
$(\text{second left},\text{second right},\text{first mask})$.

| Input state | Output pair | Output state |
| --- | --- | --- |
| $(1,0,4)$ | $(1,1)$ | $(0,1,2)$ |
| $(0,1,2)$ | $(b-4,b-4)$ | $(1,0,4)$ |
| $(1,0,4)$ | $(3,3)$ | $(0,1,2)$ |
| $(0,1,2)$ | $(b-4,b-4)$ | $(1,0,4)$ |
| $(1,0,4)$ | $(0,b-1)$, if $d=0$ | $(1,0,5)$ |
| $(1,0,4)$ | $(4,3)$, if $d=1$ | $(0,0,1)$ |

The first four rows expose the repeatable two-pair loop. For $d=0$,
center one gives $z=0$, $T$ center $b-1$, and the first carry pair
$(1,0)$ accepts original complement center $q-1$. For $d=1$, center
two gives $z=1$, $T$ center $b-2$, and first pair $(0,0)$ accepts the
same complement center. Together with the explicit splits (17), this
proves (16) for every parameter.

Write $`W_{k,d}=bV_{k,d}+1`$. Its compressed endpoints are $(b-4,1)$.
The first $2k$ inner opposite sums of $V_{k,d}$ are $b-1$. The next
sum is $b-4$ if $d=0$, or $b$ if $d=1$. The carry rule in
[Reachable plateau carries](reachable-plateau-carries.md) therefore gives

```math
\text{first noncritical inner depth}=2k+1,
\qquad \text{boundary drive}=d.\qquad\text{(18)}
```

The two words for fixed $b,k$ have equal width and arbitrarily many
shared boundary digits as $k$ grows, while their drives differ. This
obstruction already lies inside $\mathcal P_1$ and satisfies the
near-mirror relation. It is not claimed to lie in $\mathcal P_6$ or
on a `021` orbit. Scalar checks of examples support (16); the
parameterized derivation above is the all-base proof.

## 4. The complete critical-prefix graph

Let $W=bV+1\in\mathcal P_k$, with $`|V|=m`$ and stable compressed
endpoints

```math
v_0=b-4,\qquad v_{m-1}=1.\qquad\text{(19)}
```

The raw folded word starts with pairs

```math
(1,1),\qquad (b-4,h),\quad h\in\{b-4,b-3\}.\qquad\text{(20)}
```

The alternatives for $h$ follow either from the previous-output
near-mirror relation or directly from the second-addition carry equations.
Every accepted word of width at least four is covered by these initial
states. Shorter words have no deep interior and obey the bound directly.

Define the graph state to be $(h,q)$, where $h$ is the most recently
read high digit and $q$ is the exact folded $\mathcal P_k$ state. Its
outgoing critical edges have

```math
l=b-1-h,\qquad q'=\mathrm{step}(l,h',q),\qquad
                        (h,q)\longrightarrow(h',q').\qquad\text{(21)}
```

Every legal matching high digit $h'$ is considered. Rejecting transitions
give no edge. Starting from all states after (20), breadth-first
exploration runs until every discovered state has been fully expanded.
The preserved certificate lists those states and every edge, including
states without accepted finite completions.

To check the index convention, let $n=m+1$ be the width of $W$. After
the two initial pairs, the next pair has low digit $w_2$ and the previous
high digit is $w_{n-2}$. Their sum is
$`v_1+v_{m-2}=s_1`$. More generally, an edge reading pair number $j$
(counting the first pair as zero) enforces $s_{j-1}=b-1$. Thus a path
of $L$ edges imposes exactly

```math
s_1=s_2=\cdots=s_L=b-1.\qquad\text{(22)}
```

No inner critical sum was imposed by the two initial pairs themselves.

The complete graphs give:

| Base | Raw predecessor depth | States | Edges | Longest critical path |
| --- | --- | --- | --- | --- |
| 14 | 1 | 32 | 64 | cyclic |
| 14 | 2 | 148 | 154 | 17 |
| 14 | 3 | 210 | 208 | 17 |
| 14 | 4 | 178 | 176 | 17 |
| 14 | 5 | 162 | 160 | 17 |
| 14 | 6 | 162 | 160 | 17 |
| 1634 | 1 | 32 | 64 | cyclic |
| 1634 | 2 | 18,026 | 18,028 | 1637 |
| 1634 | 3 | 316 | 314 | 55 |
| 1634 | 4 | 210 | 208 | 35 |
| 1634 | 5 | 114 | 112 | 19 |
| 1634 | 6 | 72 | 70 | 12 |

All twelve searches completed under a 50,000-state cap and a 30-second
time cap, checked between complete state expansions. The cap can be
overshot within an expansion; a capped exploration never asserts
acyclicity or a depth bound. All states in the saved complete graphs
are reachable from their listed initial states.

## 5. The all-width depth theorem, including centers

Suppose a complete graph in Section 4 is acyclic, with longest path
length $L$. Any accepted word in the specified boundary class with a
first noncritical inner sum at depth $r$ has $r-1$ initial critical
sums. Except for the final compressed center, these sums are exactly
the graph edges in (22). Hence $r-1\le L$ and

```math
r\le L+1.\qquad\text{(23)}
```

There are two center cases to check explicitly (here $a\ge2$; the
shorter words were handled above):

* If $W$ has odd width $2a+1$, then $V$ has even width $2a$. Its last
  radial sum is the center digit of $W$ plus the last previously read
  high digit. This sum is tested after $a-2$ graph edges, at depth
  $a-1$. It may decide the carry or complete an all-critical interior.
* If $W$ has even width $2a$, then $V$ has odd width $2a-1$. Its last
  radial sum is twice the last high digit of $W$, again tested at depth
  $a-1$ after $a-2$ graph edges. In an even base it cannot equal the
  odd value $b-1$, so it necessarily decides if no earlier sum did.

These observations also handle words that end before the maximum graph
depth. An all-critical interior has **no first noncritical depth**;
one must not assign it a fictitious depth $L+1$. Its carry is zero,
because the outer sum $s_0=b-3$ has already killed the initial carry.
In an even base it can only have even compressed width $2a$, and its
$a-2$ graph edges imply

```math
m=2a\le 2L+4.\qquad\text{(24)}
```

For base 1634 at depth six, $L=12$. Equations (23) and (24) give the
announced noncritical depth bound 13 and all-critical width bound 28.
Knowing the width and the available radial sums $`s_0,\ldots,s_{13}`$
suffices to determine the drive. This is a finite observation window
for the drive, not a proof that those radial sums have a closed update
law independent of deeper digits.

The same certificate method gives bound 18 in the base-14 depth-six
class. Equal longest-path values at several predecessor depths do not
establish stabilization of the image languages.

## 6. Transfer to the saved `021` orbit

The fixed-width identity

```math
F_b(01)=021\qquad(b\ge3)\qquad\text{(25)}
```

follows directly from (3), or from (1). Let $W_0=021$ and
$`W_{t+1}=F_b(W_t)`$. If every step through $W_t$ has remained last-one,
then $`W_t\in\mathcal P_{t+1}`$ using (25) and the actual preceding
states. In particular $`W_t\in\mathcal P_6`$ for every $t\ge5$ on that
continuing prefix. This is a conditional all-future implication; it
does not presume that the plateau lasts forever.

The previously audited base-1634 records contain 4546 stable-boundary
input states, all with $t\ge5$. Their first decisive inner depth was
at most two. The present bound 13 is weaker numerically, but it is a
uniform theorem for the larger six-image boundary class, including
widths beyond the saved trajectory. The old records and validation
remain the source for the actual orbit's 8190-map prefix.

## 7. Certificate, independent audit, and reproduction

The implementation is
[`raw_plateau_images.py`](../lychrelf/raw_plateau_images.py). Run:

```sh
python3 scripts/probe_raw_plateau_carry_depth.py
python3 scripts/review_raw_plateau_images.py
python3 scripts/validate_raw_plateau_carry_depth.py
python3 -m unittest discover -s tests -p 'test_raw_plateau_images.py'
```

The generator writes a readable
[`summary`](../results/raw_plateau_carry_depth.json) and a complete
[`compressed certificate`](../results/raw_plateau_carry_depth_certificates.json.gz).
Nested tuple and frozenset states share a topological object pool:
`["n"]` represents `None`, `["i",value]` an integer, `["t",ids]`
a tuple, and `["s",ids]` a frozenset. Every child ID precedes its
parent. Graph state arrays refer to this pool; each edge records the
low digit, high digit, and target graph-state index. Interning avoids
repeating exponentially nested predecessor subsets.

The [independent validator](../scripts/validate_raw_plateau_carry_depth.py)
reconstructs transitions from equations
(7), (8), and (10)–(12), checks the complete reachable edge sets,
and independently recomputes topological order and longest paths.
It also verifies concrete family instances using the independent
digit reference map. The separate scalar review checks recognizer
membership against (1), including acceptance at both center parities.
The [validation artifact](../results/raw_plateau_carry_depth_validation.json)
binds the production sources, generator, validator, reference solver,
and saved certificates with SHA-256 hashes. It checks all 19,662 states
and 19,718 edges across the twelve graphs, plus 360 family instances
in even bases 6 through 40 with $0\le k\le9$ and both drives, and the
18 saved examples. The inherited orbit metadata confirms 4546 stable
inputs, the earliest at $t=543$, all covered by the six-predecessor
implication. No orbit transitions are recomputed by this new audit.

Focused [language tests](../tests/test_raw_plateau_images.py) exercise
raw membership, the growing-depth family, the complete bound, and
capped graph handling. Independent
[certificate tests](../tests/test_raw_plateau_carry_depth_certificate.py)
check corruption controls for the serialized certificate and graph audit.

## 8. Exploratory limits and routes that did not finish the proof

The one-predecessor critical graph had cycles in every tested even base
from 6 to 1634. The symbolic family (14)–(18) explains why increasing
the boundary window cannot repair that relaxation.

An initial base-1634 depth-two graph exploration stopped at its
10,000-state limit, with 10,002 discovered states and 10,000 recorded
edges. It was incomplete and supplied no acyclicity conclusion. The
completed 50,000-cap run above supersedes it and has 18,026 states.

Exploratory depths seven through twelve also produced a 72-state,
70-edge base-1634 critical graph with longest path 12. These finite
agreements are not a stabilization theorem; the preserved complete
certificate checkpoint stops at depth six.

The critical graph is deliberately untrimmed. To investigate whether
the stronger observed depth-two bound might hold, separate bounded
completion searches tried direct centers, 98,580 candidate transitions
with one additional noncritical pair and all feasible centers, and
41,810 selected two-pair completions. None produced a base-1634
six-image word with decision depth at least three. Those counts refer
to exploratory completion attempts, not a complete coaccessibility
calculation. They do not prove the depth-two bound and are not used
in the depth-13 certificate.

The next mathematical question is whether acceptance can trim the
critical prefix graph enough to prove a sharper window, and whether
the necessary radial values then admit a closed update description.
Neither a successful finite-prefix search nor long endpoint stability
would by itself prove an infinite plateau or a Lychrel orbit.
