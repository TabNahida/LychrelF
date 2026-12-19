# An exact quaternary core embedding and stationary-wrapper exits

The five-digit wrapper `Q0(X)=113 X 01` embeds the complete raw base-four
core map into the compressed plateau map: `P(Q0(X))=Q0(F(X))` whenever
F is defined. If F succeeds exactly T times before failure, the wrapped
plateau succeeds between T+1 and T+5 times. A central-domain failure
has exactly two residual plateau maps. The complete necessary graph
for this embedding has 15 states and 32 edges.

Consequently, existence of an indefinitely defined finite-seed base-four
plateau is equivalent to existence of an indefinitely defined finite-seed
raw or normalized core orbit. This is a reduction of two persistence
questions, not a proof of persistence, universal termination, or the
existence of an ordinary Lychrel number.

Implementation: [`quaternary_core_embedding.py`](../lychrelf/quaternary_core_embedding.py).
Certificate: [`quaternary_core_embedding_certificate.json.gz`](../results/quaternary_core_embedding_certificate.json.gz).
Independent audit: [`quaternary_core_embedding_validation.json`](../results/quaternary_core_embedding_validation.json).
The longer wrapper and its exit graph are derived first because they
explain the stationary finite-center obstruction; Section 9 then removes
two unnecessary exterior digits.

## 1. Fixed-width conventions and the two partial maps

A retained-width word is a pair `(x,m)` with `m >= 0` and
`0 <= x < 4^m`. Width zero contains the unique empty word, value zero.
Leading zeros are significant. Write `R_m(x)` for the reversal of exactly
`m` base-four digits. Every displayed digit concatenation is MSB first.

The compressed last-digit-one plateau map is

\[
 h=x+R_m(x)+1,\qquad
 P(x,m)=(h+R_m(h),m+1),\quad h<4^m.                 \tag{1}
\]

The output is retained at width `m+1`, including its possible leading
zero. Failure means that the condition in (1) fails, and does not mean
that the ambient core map ceases to exist.

The raw core map used in the repository is

\[
 \begin{aligned}
 z&=x+4R_n(x)+3-4^n,\\
 F(x,n)&=(z+R_{n+1}(z)+1,n+1).                       \tag{2}
 \end{aligned}
\]

Its source domain requires BOTH

\[
 0\le z<4^{n+1},\qquad z+R_{n+1}(z)+1<4^{n+1}.       \tag{3}
\]

The upper bound on `z` is automatic from `0 <= x < 4^n`, since
`z <= 4^(n+1)-2`; the lower bound is not. We call `z<0` a central-domain
failure and the failure of the second inequality an image-overflow
failure. No padding is removed in (2).

The lifetime of either partial map is the number of successful maps
before the first failed map. It is zero for an initially failing input.
An indefinitely defined orbit has infinite lifetime.

## 2. The exact exit branch of the stationary wrapper

Define the literal six-digit wrapper

\[
 C(X)=113\,X\,101,
 \quad C(x,m)=(23\,4^{m+3}+64x+17,m+6).             \tag{4}
\]

The frozen stationary-wrapper identity is

\[
 P(C(X))=C(P(X))\quad\text{whenever }P(X)\text{ is defined}.    \tag{5}
\]

It is a one-sided identity: `P(C(X))` is always defined, even when
`P(X)` fails. The exact omitted branch is as follows. Put `A=4^m` and
suppose

\[
 x+R_m(x)+1=A+j,\qquad 0\le j<A.
\]

Set

\[
 Y=(A+j+R_m(j),m+1),\qquad D(Y)=113\,Y\,201.         \tag{6}
\]

Then

\[
 \boxed{P(C(X))=D(Y).}                              \tag{7}
\]

Here `Y` is a valid retained-width word because
`A <= A+j+R_m(j) <= 3A-2 < 4A`.

To verify (7), the first incremented reverse-add of `C(X)` is

\[
 \begin{aligned}
 C(x,m)+R_{m+6}(C(x,m))+1
 &=40\,4^{m+3}+64(x+R_m(x)+1)+7\\
 &=41\,4^{m+3}+64j+7\\
 &=221\,J\,013.
 \end{aligned}                                     \tag{8}
\]

Its reverse-add is

\[
 93\,4^{m+3}+64(j+R_m(j))+33
 =23\,4^{m+4}+64(A+j+R_m(j))+33,                     \tag{9}
\]

which is exactly `D(Y)` at width `m+7`. In radial opposite-pair sums,
the wrapper `C` has outer prefix `214`, while `D` has `215`.

If `P` has finite lifetime `T` from `X`, let `X_T` be the first failing
center and define `Y_T` by (6). Repeated use of (5), then (7), gives

\[
 L_P(C(X))=T+L_P(C(X_T))=T+1+L_P(D(Y_T)).            \tag{10}
\]

This identity does not give a constant wrapper overhead: the new center
in `D` still requires analysis.

## 3. An exact general fixed-flank transition

This calculation works for any base `b >= 2` and any fixed flank width
`k >= 1`. It can be reused for other stationary or temporal buffers.
Put `B=b^k`, `A=b^m`, and represent the full word as

\[
 V=L\,X\,R=LBA+Bx+R,
 \quad 0\le L,R<B,\quad 0\le x<A.                  \tag{11}
\]

Use reversals at the displayed widths and define, sequentially,

\[
 \begin{aligned}
 (\alpha,l)&=\operatorname{divmod}(R+R_k(L)+1,B),\\
 (\delta,z)&=\operatorname{divmod}(x+R_m(x)+\alpha,A),\\
 H&=L+R_k(R)+\delta.                                \tag{12}
 \end{aligned}
\]

The first incremented reverse-add is `H B A + B z + l`. Therefore
`P(V)` is defined exactly when `H<B`. When it is defined, set

\[
 \begin{aligned}
 (\beta,r')&=\operatorname{divmod}(l+R_k(H),B),\\
 (\epsilon,y)&=\operatorname{divmod}(z+R_m(z)+\beta,A),\\
 (L',s)&=\operatorname{divmod}(H+R_k(l)+\epsilon,b).
                                                               \tag{13}
 \end{aligned}
\]

The next word has the same flank width and center width increased by one:

\[
 P(V)=L'\,X'\,r',\qquad X'=(sA+y,m+1).             \tag{14}
\]

All four carry quantities `alpha, delta, beta, epsilon` are bits. This
also covers `m=0`: division by `A=1` leaves an empty remainder.

A necessary finite graph can be generated on `(L,R)` by considering
both choices of `delta` and `epsilon`, rejecting `H>=B`. The other
quantities are fixed by (12)-(13). For an actual center, equations
(12)-(13) uniquely select its two branches. Thus the graph is complete
as a necessary enclosure, but an arbitrary graph path need not have
any actual finite center realizing it.

## 4. The complete quaternary exit graph

Use `b=4`, `k=3`, and start with `D`, namely `(L,R)=(23,33)`.
Exhaustive closure under (12)-(13) produces 52 states and 118 labeled
edges. The graph never reaches `C=(23,17)` again. Its only cyclic
vertex is

\[
 K=(23,1),\qquad K(X)=113\,X\,001.                  \tag{15}
\]

Its only cyclic edge is the self-loop with

\[
 (\alpha,\delta,\beta,\epsilon,s)=(0,1,1,0,3).      \tag{16}
\]

Deleting that self-loop leaves a DAG. A nonnegative integer rank
strictly decreases along every remaining edge. The maximum rank is 6
(at `D`), and `rank(K)=5`. The two exit types from `K` are

| Branch at K | Target | Target rank | Maximum successful maps including this exit |
|---|---|---:|---:|
| `delta=0`, either `epsilon` | `(23,45)` | 1 | 2 |
| `delta=1, epsilon=1` | `(24,1)` | 4 | 5 |

Every rank-zero state has no defined outer branch. The state `(23,45)`
always has exactly one further defined map, since
`23+R_3(45)+delta = 53+delta < 64`, and all its successors have rank
zero. Thus the first exit type takes exactly two successful maps
including the map leaving `K`.

The `long_graph` component of the durable certificate stores every state,
edge label, and off-loop rank. The independent validator reconstructs
every edge by per-digit addition instead of the block formulas, compares
its complete BFS closure, computes transitive closure, and constructs
ranks by backwards leaf removal. The complete rank table is appended
below, permitting direct checks that every listed edge descends except
(16).

## 5. The critical self-loop is exactly the raw core map

On the self-loop (16), a center `(u,m)` evolves by

\[
 z=u+R_m(u)-4^m,\qquad
 v=z+R_m(z)+1,\qquad
 u'=3\,4^m+v.                                      \tag{17}
\]

The loop conditions are precisely `z>=0` and `v<4^m`. Every output
center begins with digit 3. Write such a source center as

\[
 u=3\,4^n+x,
 \quad m=n+1,
 \quad R_m(u)=4R_n(x)+3.
\]

Then (17) becomes

\[
 z=x+4R_n(x)+3-4^n,
 \qquad v=z+R_{n+1}(z)+1=F(x,n)_{\rm value}.                   \tag{18}
\]

Consequently define

\[
 \begin{aligned}
 Q(X)&=1133\,X\,001,\\
 Q(x,n)&=(95\,4^{n+3}+64x+1,n+7).
 \end{aligned}                                    \tag{19}
\]

The exact embedding is

\[
 \boxed{P(Q(X))=Q(F(X))\quad\text{whenever }F(X)
 \text{ is defined}.}                             \tag{20}
\]

More precisely, `P(Q(X))` follows the unique self-loop if and only if
`F(X)` is defined. It still follows one of the off-loop edges when
`F(X)` fails. Hence (20) is not an equivalence of one-step source
domains: `P(Q(X))` itself always succeeds.

If `F` has finite lifetime `T` from `X`, the first `T` maps in (20)
keep the exact Q representation. At the next attempted F map:

* A central-domain failure selects `delta=0`, with exactly two residual
  successful P maps.
* An image-overflow failure selects `delta=1, epsilon=1`, with at most
  five residual successful P maps.

Thus, without any bounded-input assumption,

\[
 T+1\le L_P(Q(X))\le T+5.                           \tag{21}
\]

For central-domain failure the exact value is `T+2`. The graph also
shows that leaving `K` cannot return to it; such a return would form
an additional cycle. A finite path cannot use the graph's relaxed
branches to evade this conclusion.

## 6. Equivalence of the two finite-seed persistence questions

If an actual finite-width source `X` has an indefinitely defined raw
core orbit under `F`, (20) gives an infinite P orbit from `Q(X)`.
If its F orbit instead fails, (21) proves that the embedded P orbit
also fails. Thus this particular embedding preserves indefinite
survival in both directions.

Conversely, if a finite-width `V=(v,m)` has an indefinitely defined P
orbit, set `W=(4v+1,m+1)`. Direct substitution in (2) gives

\[
 F(4v+1,m+1)=(4P(v,m)_{\rm value}+1,m+2)            \tag{22}
\]

whenever `P(V)` is defined. For the calculation, with
`h=v+R_m(v)+1<4^m`, the core intermediate is `4h` at width `m+2`,
whose reversal at that width is `4R_m(h)`. Thus (22) respects every
retained width exactly. No padding is removed and the last digit
remains one forever along this construction.

It follows that

> There exists a finite seed with an indefinitely defined base-four
> compressed plateau if and only if there exists a finite seed with
> an indefinitely defined base-four raw core orbit.

The previously frozen identity for `E(W)=3W0` is different:
`F(E(W))=E(F(W))` with identical source domains. That identity permits
normalizing raw core orbits by removing E pairs. It also lifts a
normalized indefinitely defined orbit to a raw indefinitely defined
orbit, by retaining accumulated E padding. Therefore the existential
statement above is unchanged if the core orbit is normalized.
The wrapper `Q` is not E padding and is not a normalized-core return.

The outer radial prefix of Q is `213`: the embedding occupies exactly
the critical stationary-ray branch. This explains why the finite
center problem can retain the entire original core-map difficulty.
It does not establish that any finite center survives forever.

## 7. Independent bounded checks and their scope

The independent validator imports neither the new module nor its
producer. It uses per-digit addition to reconstruct both full graphs,
including every relaxed branch and every graph rank. It also checks
all actual centers of widths zero through three at every state of both
graphs, including failed-domain cases: 5,695 complete center controls,
of which 3,180 are successful transitions.

Over all 21,845 source words of widths zero through seven it checks:

* 10,965 instances of the exact C overflow formula;
* 12,005 instances of each defined-core embedding;
* 10,880 instances of C commutation and the compression identity;
* 21,845 E-padding domain controls and literal `Q=Q0(E)` identities;
* every initially failed F source against the residual lifetime bound.

It separately follows complete raw core trajectories for all 5,461
words of widths zero through six, for each embedding. The maximum
observed raw core lifetime is 10. It verifies the identity at every
successful map and replays all 10,922 complete embedded plateau orbits
to check the exact `T+residual` lifetime relation. No run reaches its
256-map diagnostic cap.

The minimal long-wrapper initial-failure witnesses include both width
zero and nonempty sources:

| Source `(x,n)` | Failure type | F lifetime | P lifetime from Q |
|---|---|---:|---:|
| `(0,0)` | image overflow | 0 | 5 |
| `(0,1)` | central domain | 0 | 2 |
| `(7,2)` | image overflow | 0 | 4 |

Across the long-wrapper full-orbit audit, residual 5 occurs 4,547 times,
residual 2 occurs 693 times, and residual 4 occurs 221 times. This
suggests a possible sharpening to image residual in `{4,5}`; only the
universal at-most-five bound and exact central residual two have been
proved here. The bounded data do not prove termination for all F inputs.
The shorter wrapper's separate counts appear in Section 9.

## 8. Reproduction and frozen-state preservation

From the repository root, run:

```sh
python3 scripts/certify_quaternary_core_embedding.py
python3 scripts/validate_quaternary_core_embedding.py
python3 -m unittest discover -s tests -p 'test_quaternary_core_embedding.py' -v
```

The certificate schema is `quaternary-core-embedding-v1`. Its independent
report has schema `quaternary-core-embedding-validation-v1` and status
`quaternary_core_embedding_independently_verified`. Both bind the new
sources and the frozen mathematical references by SHA256.

The frozen predecessor is `results/radial_checkpoint_verification.json`,
SHA256 `1363f8e2cb4f50c86231f18a652fef903e4bab55baff5f2fb8620a7505d7903c`,
with 1,068 non-overview bindings. The producer and validator both check
these bindings before writing their new artifacts. The focused tests
reject missing or duplicated edges, altered carry labels, changed ranks,
incorrect source-domain or lifetime claims, and unsupported conclusions.

## 9. A shorter embedding with a 15-state certificate

The generic flank equations also find the shorter critical state
`(L,R)=(5,1)` with flank width two, namely `11 X 01`. Its self-loop has
exactly the same labels `(alpha,delta,beta,epsilon,s)=(0,1,1,0,3)`.
Consequently

\[
 Q_0(X)=113\,X\,01,
 \qquad Q_0(x,n)=(23\,4^{n+2}+16x+1,n+5)            \tag{23}
\]

satisfies

\[
 P(Q_0(X))=Q_0(F(X))\quad\text{on the full domain of }F.       \tag{24}
\]

The entire necessary flank graph reachable from `(5,1)` has 15 states
and 32 edges. The self-loop is its only cycle. Removing it gives the
following ranks:

| L | R | Rank |
|---:|---:|---:|
| 3 | 15 | 0 |
| 4 | 7 | 0 |
| 4 | 11 | 0 |
| 4 | 15 | 0 |
| 5 | 1 | 5 |
| 5 | 13 | 2 |
| 6 | 1 | 4 |
| 6 | 2 | 1 |
| 6 | 5 | 3 |
| 6 | 6 | 1 |
| 6 | 9 | 2 |
| 6 | 10 | 0 |
| 6 | 13 | 2 |
| 6 | 14 | 0 |
| 7 | 2 | 1 |

A central-domain failure leaves for `(5,13)`, and an image-overflow
failure leaves for `(6,1)`. Thus the same universal lifetime bound
`T+1 <= L_P(Q_0(X)) <= T+5` holds. The shorter graph alone bounds a
central failure by three residual maps. Actual centers obey the
sharper exact residual two, as follows.

Write `A=4^n`. A central-domain failure requires
`x+4R_n(x)+3<A`, so `n>=1` and the low digit of `x` is zero (otherwise
`R_n(x)>=A/4`). For the center `3X`, its first sum is
`z=3A+x+4R_n(x)+3`. This is an `(n+1)`-digit word with both endpoint
digits equal to three. At the short flank state, the first off-loop
branch has `beta=0`; its center update is `u'=8A+z+R_(n+1)(z)`.
Since both z and its reversal are at least `3A`, `u'>=14A`.
Its low digit is two, because `3+3=6`; hence its reversal at width
`n+2` is at least `8A`. The next first center addition therefore
has `delta=1`, taking `(5,13)` to the terminal state `(6,10)`.
Exactly two P maps succeed after this central failure.

The short and long embeddings are related by the exact word identity

\[
 Q(X)=Q_0(E(X)),\qquad E(X)=3X0.                     \tag{25}
\]

This relation explains why the short graph is sufficient for the
persistence equivalence, while the 52-state graph remains useful for
understanding the C-wrapper exit D directly. Equation (25) should not
be read as an equality of their finite residual lifetimes: the source
core X is changed by E, and the exterior plateau can behave differently
after the embedded core fails.

The short graph is the `short_graph` component of the durable certificate.
The independent validator reconstructs and audits it using per-digit
carries. Across all 5,461 source words through width six, including their
full raw core trajectories, observed residual counts are: central 2,
693 inputs; image 4, 1,403 inputs; image 5, 3,365 inputs. The empty source
already has F lifetime zero and Q0 plateau lifetime four.

The proof establishes both embeddings at every finite retained width;
the finite-input controls are additional implementation checks. Neither
the relaxed graph nor the bounded controls assert that a finite seed
realizes an infinite plateau, and no uniform lifetime overhead for the
stationary wrapper C is claimed.

## 10. Exploratory extensions and failed routes

### A bounded search for the same embedding in other bases

The general flank equations give an inexpensive search for a literal
self-loop with the specific labels
`(alpha,delta,beta,epsilon,s)=(0,1,1,0,b-1)`. Such a loop would embed the
base-b raw core map after giving its center one leading digit `b-1`.
This paragraph derives a search condition; it does not classify every
possible embedding or establish any all-base impossibility theorem.

Put `B=b^k` and `l=R+R_k(L)+1`. The conditions `alpha=0` and `beta=1`,
with the low flank unchanged, require

\[
 l<B,\qquad R_k(H)=B-1-R_k(L).
\]

Reversal commutes with digitwise complementation, so `H=B-1-L`.
Since the requested loop has `delta=1`, equation (12) also says
`H=L+R_k(R)+1`. Hence

\[
 2L+R_k(R)=B-2.                                    \tag{26}
\]

An unchanged high flank with offset `b-1` requires
`H+R_k(l)=bL+b-1`, or equivalently

\[
 R_k(l)=(b+1)L+b-B.                                \tag{27}
\]

Conversely, (26)-(27), `0<=L,R<B`, and `l<B` force all the requested
loop labels in the exact flank equations. Thus one can enumerate L,
recover R uniquely from (26), and test (27). The domain condition on
H is automatic from `H=B-1-L`.

A bounded first-match search over bases 3 through 20 and flank widths
at most four finds a solution only in base four. Its first solution is
`k=2,L=5,R=1`, giving the short wrapper above. This result excludes
only this particular loop form within these finite bounds. Longer
flanks, different temporal behavior, or other carry labels remain open.
Reproduce the diagnostic independently of the producer with:

```python
def reverse_in_base(value, width, base):
    result = 0
    for _ in range(width):
        value, digit = divmod(value, base)
        result = base*result+digit
    return result

for base in range(3, 21):
    hits = []
    for width in range(1, 5):
        block = base**width
        for left in range((block-2)//2+1):
            right = reverse_in_base(block-2-2*left, width, base)
            low = right+reverse_in_base(left, width, base)+1
            if low < block and reverse_in_base(low, width, base) == (base+1)*left+base-block:
                hits.append((width, left, right))
        if hits:
            break
    print(base, hits)
```

### The stationary wrapper does not yet have a uniform overhead bound

For every already-failing P center of each width zero through eight,
a diagnostic scan measured the lifetime after applying C. The results
are:

| Center width | Already-failing centers | Maximum C-wrapped lifetime | One maximizing center value |
|---:|---:|---:|---:|
| 0 | 1 | 7 | 0 |
| 1 | 2 | 12 | 2 |
| 2 | 10 | 11 | 7 |
| 3 | 32 | 10 | 27 |
| 4 | 136 | 11 | 127 |
| 5 | 512 | 13 | 795 |
| 6 | 2080 | 12 | 1471 |
| 7 | 8192 | 15 | 6239 |
| 8 | 32896 | 14 | 20671 |

These are finite exploratory values, separate from the certificate's
universal bounds for Q0 and Q. Every scanned orbit finishes before
the unchanged 1,024-map cap. The nonmonotone maxima neither prove a
uniform bound nor show unbounded overhead. Equation (10) and the
reachable embedded core explain why an argument using only the outer
stationary wrapper leaves a substantive finite-center problem.

From the repository root, reproduce this table with:

```python
from lychrelf.quaternary_core_embedding import plateau_step, stationary_wrapper

cache = {}

def finite_lifetime(state):
    path = []
    for _ in range(1024):
        if state in cache:
            remaining = cache[state]
            break
        following = plateau_step(*state)
        if following is None:
            cache[state] = 0
            remaining = 0
            break
        path.append(state)
        state = following
    else:
        raise RuntimeError("the diagnostic lifetime cap was reached")
    for previous in reversed(path):
        remaining += 1
        cache[previous] = remaining
    return remaining

for width in range(9):
    count, maximum, witness = 0, -1, None
    for value in range(4**width):
        if plateau_step(value, width) is not None:
            continue
        count += 1
        duration = finite_lifetime(stationary_wrapper(value, width))
        if duration > maximum:
            maximum, witness = duration, value
    print(width, count, maximum, witness)
```

## Appendix: independently reconstructed off-loop ranks

The integers L and R encode three base-four digits each. An entry
with rank zero has no outgoing graph edge. The self-loop at `(23,1)`
is ignored only for the purpose of constructing these ranks.

| L | R | Rank |
|---:|---:|---:|
| 15 | 31 | 0 |
| 15 | 47 | 0 |
| 15 | 63 | 0 |
| 16 | 15 | 0 |
| 16 | 31 | 0 |
| 16 | 47 | 0 |
| 16 | 63 | 0 |
| 18 | 11 | 0 |
| 18 | 27 | 0 |
| 18 | 43 | 0 |
| 18 | 55 | 0 |
| 18 | 59 | 0 |
| 19 | 11 | 0 |
| 19 | 27 | 0 |
| 19 | 43 | 0 |
| 23 | 1 | 5 |
| 23 | 33 | 6 |
| 23 | 45 | 1 |
| 23 | 49 | 5 |
| 24 | 1 | 4 |
| 24 | 5 | 3 |
| 24 | 17 | 4 |
| 24 | 21 | 3 |
| 24 | 33 | 4 |
| 24 | 37 | 3 |
| 24 | 53 | 3 |
| 25 | 5 | 3 |
| 25 | 21 | 3 |
| 25 | 37 | 3 |
| 25 | 58 | 0 |
| 26 | 10 | 0 |
| 26 | 13 | 1 |
| 26 | 29 | 2 |
| 26 | 45 | 2 |
| 26 | 58 | 0 |
| 26 | 61 | 2 |
| 26 | 62 | 0 |
| 27 | 2 | 1 |
| 27 | 13 | 2 |
| 27 | 18 | 1 |
| 27 | 29 | 2 |
| 27 | 30 | 0 |
| 27 | 34 | 1 |
| 27 | 45 | 2 |
| 27 | 46 | 0 |
| 27 | 50 | 1 |
| 27 | 61 | 2 |
| 27 | 62 | 0 |
| 28 | 2 | 1 |
| 28 | 18 | 1 |
| 28 | 34 | 1 |
| 28 | 50 | 1 |

