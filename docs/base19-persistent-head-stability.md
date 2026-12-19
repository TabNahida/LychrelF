# A persistent base-nineteen head forces the stationary block

Let Q be the retained-width base-nineteen auxiliary map

    V=X+R_n(X),  Q(X,n)=(V+R_n(V)+1,n+1), if V<19^n.

The stationary radial block is S=(16,23,9). All radial pairs below are
genuine, disjoint pairs, ordered from outside inward.

**Persistent-head theorem.** If an infinite Q orbit of a finite word
eventually has outside radial sum 16 at every step, it eventually has
the full three-pair prefix S at every step.

In fact, combining this with the inherited exact inverse theorem shows
that every image from time one already begins S. The original source
has width at least six and begins with a triple in

    T={7,16} x {23,32} x {0,9}.

These conclusions are conditional on infinite survival. They do not
assert the existence of an infinite Q orbit, and do not assert that
a long finite head run has already become stationary.

## 1. The five possible second pairs

The [second-pair theorem](odd-persistent-head-second-pair.md) implies
that sufficiently far along the hypothesized infinite head-16 tail,
the second radial sum belongs to

    {23,24,25,26,27,32}.

Put D=X-23. For these values the exact containing recurrence is

    D'=2D+r-18*[D>=9],  r in {0,1}.

The bit r is the actual inward first carry; treating both bits as
possible only enlarges the necessary relation. The value X=26 has
successors 29 or 30, so it cannot occur on this tail. The remaining
five values form the seven-edge relation

    23 -> 23,24;
    24 -> 25;
    25 -> 27;
    27 -> 32;
    32 -> 23,24.

This graph admits both the nonconstant four-cycle and excursions
through 23. The argument below includes all these possibilities.

## 2. An exact finite spatial relation at each radius

For a radial prefix A of p pairs, its possible next p pairs depend
on the remaining center only through its outgoing first and second
carries, at the incoming bits supplied by the prefix. Four constant
summary centers supply every combination of these two responses.
At base 19 they may be represented by the low-first words

| Center | Six-bit summary |
|---|---|
| [0] | 000000 |
| [0,10] | 011011 |
| [1,18] | 100100 |
| [18] | 111111 |

The [finite-tail closure theorem](critical-prefix-entry-languages.md)
proves completeness of these four choices for one spatial edge.
The [exact exterior map](center-carry-summary.md) computes its output
p pairs without resolving a neutral carry by guesswork. Therefore
the four responses give the exact union of possible prefix edges over
finite centers. This statement does not make arbitrary temporal paths
in that union compatible.

Define V_2={(16,x):x=23,24,25,27,32}. For a finite vertex set V_p,
let G_p contain each of the four-response prefix edges whose target
also lies in V_p. Repeatedly remove vertices having no outgoing edge
to a remaining vertex. Call the resulting survivor set K_p. Then set

    V_(p+1)={A followed by z : A in K_p, 0<=z<=36}.

On an infinite actual tail, once widths are at least 2p and the
second-pair restriction holds, every p-pair prefix belongs to K_p.
Indeed it gives an infinite path in G_p and cannot be removed at any
finite pruning round. Its next spatial extension therefore lies in
V_(p+1). This induction justifies restricting later radii to the
previous survivor set; no finite-word search cutoff is imposed.

## 3. The complete radius-five certificate

The producer and an independent raw-column reconstruction give:

| p | Vertices in V_p | Distinct edges in G_p | Vertices in K_p | Strict pruning rounds |
|---:|---:|---:|---:|---:|
| 2 | 5 | 7 | 5 | 0 |
| 3 | 185 | 270 | 55 | 5 |
| 4 | 2035 | 3025 | 125 | 8 |
| 5 | 4625 | 7290 | 2060 | 7 |

The decisive finite fact is stronger than a classification of cycles:

> Every edge of the induced graph on K_5 has a target beginning S.

Thus an actual infinite tail represented in K_5 has prefix S after
one further map. It keeps that prefix on every later map. This proves
the persistent-head theorem, since retained width increases by one
at each defined map and eventually supplies five genuine pairs.

The [producer report](../results/base19_persistent_head_stability.json)
stores every vertex, every indexed edge, all pruning layers, and the
final induced-edge check. The
[independent review](../results/base19_persistent_head_stability_review.json)
reconstructs the entire relation from the raw digit/carry equations,
without importing the summary API or the producer. It also reconstructs
the initial six-to-five restriction. These are finite certificates for
a theorem about all widths and all future times under its hypothesis,
not samples of finitely many orbits.

The preliminary scalar and shorter-radius relations retain nonconstant
cycles. Radius five removes their possible infinite continuation even
when transitions through the stationary second sum 23 are allowed.
It does not exclude the already verified finite repeated-cycle witnesses.

## 4. Backward propagation and an infinite-orbit normal form

The inherited [base-nineteen growth theorem](auxiliary-growth-returns.md),
including its short-center boundary, proves two facts:

1. If Q^t(C) begins S at any t>=2, then every Q^u(C), 1<=u<=t,
   begins S and C begins a triple in T.
2. Writing C=U[c] with U in T, removing the first S block from
   Q^u(C) leaves exactly Q^u(c) for 2<=u<=t. The retained width
   of c is six less than that of C.

Apply these facts at arbitrarily late times to the persistent-head
theorem. They prove its stronger assertion about all images from time
one, and supply an infinite inner Q orbit after removing one block.
The initial source need only begin U in T; it need not begin S.

Now take any hypothetical infinite base-nineteen Q orbit from a finite
word C of width n. The [summary dwell dichotomy](odd-summary-dwell-and-head-trap.md)
says that it either visits summary 000000 infinitely often or eventually
has head 16. In the latter case, apply the new theorem and strip one
block as above. Repeat on the infinite inner orbit. Each strip removes
six source digits, so the procedure must stop after k<=floor(n/6)
strips. At the stopping center c, summary 000000 occurs infinitely
often; otherwise the dichotomy would permit one more strip.

Consequently every such hypothetical infinite orbit has a representation

    Q^u(C)=S^k[Q^u(c)] for every u>=2,                (1)
    width(c)=n-6k,
    Phi(Q^u(c))=000000 for infinitely many u.

The notation in (1) specifies the exterior radial sums; the remaining
center is the exact retained integer. The source C begins k triples
from T. Allow k=0, so c need not be shorter. A width-zero remaining
center is handled by applying the dichotomy after its first defined
map. This normal form excludes an eventual persistent head in a
minimal-width hypothetical infinite source, but it does not exclude
infinite visits to 000000 and proves no universal Q termination.

## 5. Reproduction and scope

```sh
python3 -B scripts/verify_base19_persistent_head_stability.py
python3 -B scripts/review_base19_persistent_head_stability.py
```

The result is specific to base 19 and its block S. No analogous
stationarity theorem for every odd base is claimed. No new ordinary
Lychrel number, short-kernel return exclusion, or infinite compatible
prefix-graph cycle is constructed. The remaining infinite-orbit question
has been reduced to a center with infinitely many low-summary visits.
