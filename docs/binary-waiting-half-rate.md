# Half-rate padding and finite normalized binary waiting dynamics

**English** · [简体中文](binary-waiting-half-rate.zh-CN.md) · [Topic index](topics.md)

## 1. The all-time theorem

Let `W=L0 P1` be the actual partial binary waiting map, `E(M)=1 M 0`,
and `p(M)` the number of removable outer E pairs. Every middle retains
its specified width, including leading zeros. If `g>=1` waiting loops
are defined, then

```math
\boxed{p(W^g(M))\ \ge\ p(M)+\left\lfloor\frac{g-1}{2}\right\rfloor.}
\qquad\text{(1)}
```

This proves the previously observed half-rate pattern for every finite
input width and every waiting count. It includes the universal five-wait
and seven-wait bounds of two and three E pairs. The argument is a small
regular-language invariant plus a shortest-counterexample proof; it does
not extrapolate those fixed-time results or a finite trajectory scan.

Write `m_0=width(M)-2p(M)`. Every normalized waiting iterate has width at
most `m_0+2`; at odd positive times its width is at most `m_0+1`.
Consequently **every infinite waiting orbit is eventually periodic after
normalization**. There is no indefinitely growing aperiodic normalized
binary waiting orbit. Its period is even, but this note does not prove
that every period is two.

These statements concern the binary waiting map at the fixed exterior
`K_w`, for `w>=3`. They neither classify arbitrary binary reverse-and-add
orbits nor establish infinitely many completed returns. An infinite wait
completes no later reset. The original unnormalized integers keep growing
even after their normalized middles become periodic.

## 2. Padding and normalized endpoint words

For value `x` at width `m`, put `C=2^m` and

```math
u=x+R_m(x)-C,\qquad v=u+R_m(u)+1.
```

A waiting loop is defined exactly when `u>=0` and `v<C`, and then
`W(x,m)=(C+v,m+1)`. The frozen
[waiting identities](binary-waiting-loops.md) prove

```math
W(E(M))=E(W(M))
\qquad\text{(2)}
```

with equivalent domains. Padding depth therefore never decreases during
defined waits. Normalize after each loop and let `a_t>=0` be the number
of newly removed pairs at that step. Then the cumulative increase in
padding depth is `a_1+...+a_g`, and the normalized width increment at
step `t` is `1-2a_t`.

The [two-cycle language proof](binary-waiting-attractor.md), using the
binary overflowing-addition endpoint lemma, establishes that every
normalized waiting image begins and ends with one. Let `N` be the set
of all such fixed-width words, including the one-bit word `1`. Its
folded encoding has the three-state automaton given in the certificate.
This endpoint condition is used only after an actual waiting step;
the initial middle may start with zero or have width zero.

## 3. The raw two-wait image as a finite invariant

Let `U` be all finite fixed-width binary words and define

```math
J=W^2(U),\qquad K=N\setminus J. \qquad\text{(3)}
```

Here `J` is a **raw** image: its words have not been normalized and
no arbitrary padding is inserted or stripped in the image definition.
The distinction is essential. For a set `L`, write `W^{-1}(L)` for
the defined preimage under one actual wait. Define

```math
A=N\cap W^{-1}(N),\qquad
Q(L)=N\cap W^{-1}\bigl(E(W^{-1}(L))\bigr). \qquad\text{(4)}
```

The two all-width language facts proved by the certificate are

```math
\boxed{A\cap J=\varnothing,\qquad Q(K)\cap J=\varnothing.}
\qquad\text{(5)}
```

Since `Q(K)` is a subset of `N`, the second identity is equivalent to
`Q(K) subset K`. Thus `K` is closed under the backward operation that
adds a normalized absorption pattern `(1,0)`.

The dynamical meaning is exact. A normalized state whose next loop
absorbs zero pairs belongs to `A`, hence to `K`. Suppose a normalized
state `X` first absorbs one pair and then zero pairs, reaching normalized
state `Y`. If the intermediate normalized state is `Z`, then

```math
W(X)=E(Z),\qquad W(Z)=Y. \qquad\text{(6)}
```

If `Y` is in `K`, equation (6) puts `X` in `Q(K)`, hence in `K`.
Induction now gives

> Every normalized source that completes a pattern `(1,0)^r,0`, for
> any `r>=0`, belongs to `K` and therefore has no raw two-wait predecessor.

It follows that no actual normalized absorption sequence can contain

```math
0,0,\underbrace{1,0,\ldots,1,0}_{r\text{ pairs}},0. \qquad\text{(7)}
```

Indeed, strip the initial source padding using (2). After the first two
zero-absorption waits the current state is both normalized and an actual
member of `J`. The remaining pattern would place it in `K`, a contradiction.
This argument excludes an unbounded regular set of temporal patterns;
it does not stop after testing a fixed number of waits.

## 4. Why these patterns exclude every half-rate counterexample

Assume (1) fails somewhere, and choose the smallest failing waiting count
`g` among all finite sources. Strip its initial padding. Let
`a_1,...,a_g` be its absorption sequence. Every shorter segment of this
orbit satisfies (1), because each segment starts from another allowed
finite middle and has fewer than `g` steps.

The first failure cannot be at an even count `2k`: its required lower
bound `k-1` is the same as at `2k-1`, and depth cannot decrease.
Thus `g=2k+1` and its total absorption is at most `k-1`. The bounds are
trivial for `g=1,2`, so `k>=1`.

For `k=1`, total absorption is zero and the prohibited pattern is `0,0,0`.
For `k>=2`, its final segment of length `2k-1` must absorb at least
`k-1`. Hence the total equals `k-1` and `a_1=a_2=0`.
Inductively, suppose the first `2j` entries have sum `j-1`, with the
shape `0,0,(1,0)^(j-1)`, where `1<=j<k`. The prefix of length `2j+1`
requires at least `j` pairs, so `a_(2j+1)>=1`. If `j<k-1`, the suffix
after position `2j+2` has odd length `2(k-j)-1` and requires at least
`k-j-1`; therefore the first `2j+2` entries sum to at most `j`.
If `j=k-1`, the same upper bound follows from the total `k-1=j`.
In either case

```math
a_{2j+1}=1,\qquad a_{2j+2}=0.
```

The remaining last entry is zero. Thus every shortest counterexample
would have exactly the pattern `0,0,(1,0)^(k-1),0`, forbidden by (7).
This contradiction proves (1) for all `g` simultaneously.

## 5. Exact finite-state certificate, including the centers

Pair symbol `low+2*high` records two opposite bits. Terminal symbols
`4,5,6` record an empty, zero-bit, or one-bit center. Every represented
finite word ends at exactly one of these terminals. In growing operations
the center itself may grow; the transducer carries its appended high bit
through the exact center equations.

The construction uses the frozen exact forward and backward one-operation
transducers. For opposite input bits `a,z`, low incoming carry `c`, high
outgoing carry `d`, and inward high carry `d'`, they impose

```math
2c'+l=a+z+c,\qquad h=a+z+d'-2d\in\{0,1\}. \qquad\text{(8)}
```

An L operation requires outgoing high carry one and discards that
overflow. A P operation requires high carry zero, appends a leading one,
and increases width by one. The folded memory delays the high output
digit to align the changed width. At a remaining center word `x` of width
`n=0` or `1`, the exact high carry is
`floor((x+R_n(x)+c)/2^n)=d`. The result retains its low `n` bits and the
buffered high bit for a growing operation. These conditions establish
equivalence to actual finite arithmetic at both parities, not merely
necessity at the boundary.

The complete graph sizes are:

| Language or operation | Reduced DFA states |
| --- | ---: |
| Successive forward phases `L0,P1,L0,P1` | 5, 47, 105, 425 |
| `J=W^2(U)` | 425 |
| `K=N\J` | 427 |
| Backward phases `P1,L0` from N | 3, 4 |
| `A=N intersection W^-1(N)` | 4 |
| Backward phases `P1,L0` from K | 260, 1038 |
| Prefix one E pair | 1039 |
| Further backward phases `P1,L0` | 793, 707 |
| `Q(K)` after intersection with N | 707 |

The complete intersections in (5) contain respectively only **three**
and **five** reachable product states, with no accepting state. No
state budget is hit; the unchanged cap remains 100,000.

Complementation completes J with a rejecting sink and flips acceptance,
then intersects with N. This ensures that the complement is taken on
actual normalized finite-word encodings. Prefixing E adds a new initial
edge with symbol `2`; this is a literal one-pair prefix, not an arbitrary
padding closure. The certificate retains all intermediate DFAs and all
intersection products, so both facts can be checked without trusting
their reported status fields.

## 6. Width bounds, eventual periodicity, and a terminating decision

Every g-step unnormalized output has width `width(M)+g`. Subtracting
twice (1) gives

```math
\mathrm{width}(N(W^g(M)))\le
\begin{cases}
m_0+1,&g\text{ odd},\\
m_0+2,&g\text{ even and positive}.
\end{cases} \qquad\text{(9)}
```

At time zero its normalized width is `m_0`. All normalized images have
both endpoints one. At widths at most `H=m_0+2`, there are exactly

```math
1+\sum_{n=2}^{H}2^{n-2}=2^{H-1}=2^{m_0+1}=:B \qquad\text{(10)}
```

such words. This is an upper bound on the visited set; many words need
not lie in the actual waiting image. If `B+1` waits succeed, the `B+1`
normalized states at positive times must contain a repetition.
The normalized map is deterministic, so a repeat proves indefinite
continuation. Conversely a finite waiting run has at most `B` successful
loops before first-carry failure or reset. These are deliberately coarse
bounds, not attained maximum lifetimes or periods.

The implementation therefore decides a finite middle's waiting fate by
normalizing each exact step until an exit or repeated `(value,width)`.
There is no empirical time cutoff. The proved state bound guarantees
termination, although its exponential worst-case size may be impractical
for wide input words. Width parity changes at every normalized step, so
the eventual cycle period is even. If its period is `2h`, width balance
and (2) give an exact raw return `W^(2h)(X)=E^h(X)`.

The existing complete period-two target is useful for early recognition,
but the decision and periodicity theorem do not assume every cycle has
period two. Excluding primitive longer cycles remains a separate problem.

## 7. Failed approaches and scope of the computational evidence

A simpler rank based only on the number of forthcoming zero-absorption
steps fails: the pattern `(1,0,0)` is possible. The exact normalized path

```text
143/8 -> 65/7 -> 163/8 -> 383/9
absorptions: 1, 0, 0
```

is a counterexample. The new invariant instead retains whether a word
has **two raw predecessors**, and excludes `0,0,(1,0)*,0`.
The earlier proposed inclusion `W^3(U) subset E(W(U))` also remains
false; its frozen witness strips to `253/8`, which has no raw one-wait
predecessor. No part of the present proof assumes that inclusion.

Direct backward proofs for five waits/two E pairs and seven waits/three
E pairs both completed. A nine-wait/four-pair attempt reached the
unchanged product cap at 100,001 discovered states, after complete
reduced stages of sizes `6,12,11,37,71,220,395,1162,2407,7621,14194,43923`.
That representation attempt is incomplete; the uniform theorem is proved
by (5), not by completing it or increasing its cap.

Building the least backward closure of the pattern language directly
also grows: its first two union automata have 53 and 1334 states. The
next inverse attempt reaches the unchanged 100,000-subset cap, with
59,598 product states. Replacing that growing closure by the finite
superset `K=N\W^2(U)` is the decisive invariant step.

The independent validator reuses only frozen independent forward/backward
checkers, not the new producer or package arithmetic. It reconstructs
every one-operation NFA using output-digit carry enumeration and proves
full NFA/DFA equivalence. Separate products verify complementation,
intersection, and prefixing, and independently recheck both empty graphs.
Finite full-integer controls supplement these all-width checks and test
the normalized width and finite-fate assertions. All 934 non-overview
bindings of the prior padding checkpoint remain frozen.

```bash
python3 scripts/certify_binary_waiting_half_rate.py
python3 scripts/validate_binary_waiting_half_rate.py
python3 -m unittest tests.test_binary_waiting_half_rate -v
```

The artifacts are `results/binary_waiting_half_rate_certificate.json.gz`
and `results/binary_waiting_half_rate_validation.json`.
