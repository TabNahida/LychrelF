# Every infinite quaternary Q orbit eventually has periodic growth

## 1. The new all-width result

Use the retained-width base-four auxiliary map

    h=c+R_n(c),
    Q(c,n)=(h+R_n(h)+1,n+1), provided h<4^n.

Leading zeros and the empty word are retained. Write S=(2) for one
outside-in opposite-digit sum. Let N remove every initial radial pair
of sum two, leaving the exact literal center. The previous
[defect theorem](quaternary-auxiliary-defects.md) recognized exactly
the growth equation radial(Q^2(C))=S radial(C).

**Theorem.** For every finite source (c,n), whether its Q orbit is
infinite is decidable by a finite calculation. Every infinite orbit
eventually enters a finite cycle of normalized two-map states. On that
cycle each two-map block adds exactly one S pair. In particular, for
some finite p>=1 and some orbit term C,

    radial(Q^(2p)(C)) = S^p radial(C).                 (1)

This is an eventual growth theorem for *every* infinite finite-seed
Q orbit, with no cutoff on the source width or temporal period. After
one further Q map, (1) gives an exact literal-word formula:

    Q^(2p)(Q(C)) = 1^p Q(C) 1^p.                      (2)

The proof does **not** show p=1. It therefore does not yet prove that
every infinite orbit enters the earlier 41-state two-map language.
It does reduce that remaining question to exclusion of nontrivial
cycles in a concrete normalized map. No ordinary Lychrel assertion
is made: all results concern Q.

## 2. Stripping stationary pairs preserves infinite survival

For every center whose Q step exists, the frozen padding identity is

    Q(S[c]) = 1 Q(c) 1.                               (3)

It gives equality of literal centers, regardless of the source pair's
digit split. This implication also has a useful converse at the level
of infinite survival.

Suppose the inner Q step fails. Set M=4^m and
c+R_m(c)=M+h, with 0<=h<M. The first sum of S[c] has outer blocks
2 and 3, and inner block h. It fits the full source width. In the
second addition the low column is 2+3+1=6, with low digit two; the
high block is 3+2=5, with a new leading one. Hence Q(S[c]) exists
and its outer pair has sum three.

For any source whose outer pair has sum three, a defined Q first
addition forces its high inner carry to be zero. Both intermediate
outer digits are three. The second low column is 3+3+1=7, while the
new highest digit is one. Thus any defined next output has outer
pair sum four, at which Q is undefined. Consequently S[c] has at
most two successful maps when Q(c) is already undefined.

If c has finite lifetime T, (3) applies for its first T maps and the
argument above applies at the failed center. Induction in k gives

    T <= lifetime(S^k[c]) <= T+2k.                     (4)

In particular, S^k[c] has an infinite orbit if and only if c does.
This conclusion is stronger than the conditional identity (3), and
does not assume equality of the one-step source domains.

## 3. A forbidden prefix in every Q image

No literal Q image has a radial prefix

    (2)^k (0,1), for any k>=0.                         (5)

Here is an exact finite carry proof. Use the frozen local Q state
q=(c,d,e,f,kappa), its two roots (0,0,1,h,h), and paired-column
equations

    u=s+c-4c',       v=s+d'-4d,
    a=u+v+e-4e',     z=u+v+f'-4f,
    output=a+kappa,  next=(c',d',e',f',z).             (6)

All carries are bits and all digits lie in 0..3. To read a required
output prefix, retain every legal input sum s in 0..6 and every
inward carry choice. After zero, one, two, and three output symbols
equal to two, the reachable state sets have sizes 2,4,8,16. The
sixteen-state set maps to itself under another output two. It is
exactly

    F={(c,d,e,f,1-e+f): c,d,e,f in {0,1}}.             (7)

The earlier sets are subsets of F. There is also a short algebraic
check of the closure: an output two from F forces a=1+e-f and hence
u+v=4e'+1-f. Legality of z=4e'+1-5f+f' forces e'=f, giving
z=1-e'+f', exactly the relation defining F. From F, an output zero
requires kappa=a=0, so e=1,f=0 and u+v=3. Legality then forces
e'=1,f'=0,z=3. Thus every edge emitting zero ends with pending
digit kappa=3. Any next radial output is a+kappa>=3, so it cannot
be one. This proves (5) if both output pairs come from paired source
columns.

There is one boundary case: the final output pair can come from an
odd source center. Its value is again a+kappa, where

    2x+c=z+4d,  2z+e=a+4f,  0<=z,a<4.

With kappa=3 it cannot equal one either. This checks the exact center
closure and covers sources too short for another paired-column step.
The empty source has a one-digit output and cannot contain (5).

It follows that N(y), for any actual Q image y, never starts with
radial sums (0,1), even though N(y) need not itself be a Q image.
This distinction matters in the argument below.

## 4. Three pairs suffice to force a new stationary pair

Consider a source of retained width at least six. Its first three
radial pairs form a word in {0,...,6}^3. Equation (6), with both Q
roots and all inward carries, gives a finite necessary transition
graph on those 343 words. It has 686 carry paths and 416 distinct
directed prefix edges. Its unconstrained interior is intentional:
every actual Q step projects to an edge, but some edges may have no
finite center realization.

Repeated sink deletion leaves exactly the following 27 prefixes.
The table gives their complete successor sets within that surviving
subgraph; all other successors are irrelevant to infinite paths.

| Prefix | Surviving successors |
| --- | --- |
| 013 | 143 |
| 015 | 143 |
| 016 | 140,141 |
| 041 | 213,214 |
| 042 | 213 |
| 043 | 213,214,221 |
| 044 | 222 |
| 045 | 222 |
| 060 | 222 |
| 061 | 220,221,222 |
| 063 | 220,221 |
| 140 | 041,042 |
| 141 | 041,043,044 |
| 142 | 042,043 |
| 143 | 043,044 |
| 150 | 063 |
| 151 | 063 |
| 201 | 213,214 |
| 203 | 213 |
| 204 | 221,222 |
| 206 | 222 |
| 213 | 203 |
| 214 | 204 |
| 215 | 203,206 |
| 220 | 221,222 |
| 221 | 220,221 |
| 222 | 222 |

Each removed prefix is assigned a nonnegative rank strictly greater
than every successor's rank; removed prefixes never point to a
surviving prefix. The maximum removed rank is six. Every surviving
prefix has a surviving successor. These checks certify the exact
set of vertices admitting an infinite path, without treating a
necessary prefix path as a sufficient infinite integer orbit.

In the table, every two-edge path whose initial prefix does not begin
01 ends at a prefix beginning with two. This is immediate from the
listed edges and is also checked for all two-edge paths. The only
three-step delays are 013,015,016, precisely the cases forbidden by
(5) after removing stationary pairs from a Q image.

Thus, if c is an infinite-orbit normalized center of width at least
six obtained from an actual Q image, Q^2(c) begins S. Removing at
least one pair gives

    width(N(Q^2(c))) <= width(c).                      (8)

Both Q maps exist because c is assumed infinite, using Section 2.

## 5. Exact small-center boundary check

For widths zero through five, enumerate all radial centers with no
initial pair two and no initial pair sequence 01. There are exactly
240 such centers. Direct literal addition makes 235 fail after a
finite number of maps. The five remaining centers are listed below;
their future is certified by the previously proved two-map language.

| Initial literal word | Q output | Q^2 output | Width after N(Q^2) |
| --- | --- | --- | ---: |
| empty | 1 | 11 | 0 |
| 1 | 11 | 111 | 1 |
| 021 | 0310 | 01112 | 1 |
| 030 | 0202 | 11111 | 1 |
| 0130 | 01112 | 111111 | 0 |

The list covers every legal radial split: Q depends only on radial
pair sums and the odd central digit. Finite failure is proved by the
recorded direct steps; positive membership is proved by an exact
two-map return at the recorded endpoint. No unsuccessful bounded
run is classified as infinite. The table verifies (8) also at these
small widths. The full 240-case record, not just the five positive
rows, is included in the certificate.

## 6. The bounded normalized orbit and decision algorithm

Start with any finite source C of width n. If Q(C) is undefined, its
orbit is finite. Otherwise set

    c_0=N(Q(C)),
    c_(i+1)=N(Q^2(c_i)) whenever both inner maps exist.  (9)

Along any infinite original orbit, Section 2 ensures every c_i is
infinite. Conditional padding (3) proves inductively that c_i is
exactly the normalization of the actual Q image Q^(2i+1)(C).
Therefore (5) applies at every iteration, even though c_i itself
need not be an image. Sections 4-5 now give

    width(c_(i+1)) <= width(c_i) <= n+1.               (10)

This proves the finite-state reduction. A practical exact algorithm
computes (9), identifies states by retained width and radial code,
and stops at the first of:

* an undefined inner Q map: classify the original source as finite;
* an increase of normalized width: classify it as finite, by (10);
* a repeated radial state: classify it as infinite.

The first rejection is justified by (4); the second by the necessary
condition (10). A repeated state is sufficient, independently of the
necessary prefix filtering: all maps on its recorded cycle actually
exist, and (3) supplies arbitrarily many repetitions with padding.
The algorithm needs no guessed iteration cap.

Before it stops, widths never exceed width(c_0). There are at most

    B_N = sum_(m=0)^N 7^floor(m/2) * 4^(m mod 2),
    N=width(c_0)<=n+1,                                (11)

radial states. Thus at most B_N distinct normalized nodes can be
visited. This is a finite computability bound, not a claim that large
instances are inexpensive.

## 7. Why every surviving cycle gives exact periodic growth

Let a repeated normalized cycle contain p two-map blocks. If block i
removes k_i pairs, its width change is 2-2k_i. No width increases
along a retained cycle, so each k_i>=1. Returning to the initial
width gives sum k_i=p, forcing every k_i=1. Each individual cycle
edge is therefore an actual return

    radial(Q^2(c_i)) = S radial(c_(i+1)).              (12)

Composing (12) with (3) proves (1). Apply Q once more to turn all
radial exterior pairs into literal ones, obtaining (2). This is a
finite set of persistent center defects, with a possibly nontrivial
finite temporal period. The period is discovered by the algorithm;
no universal period bound or period-one collapse is inferred.

## 8. Experiments, failed shortcuts, and verification

The independent checker rebuilds the 686 prefix carry paths by
enumerating all four inward bits, checks the 416-edge graph, its
27 surviving vertices, all removed ranks, the image-prefix sets,
and the exact odd-center exclusion. It separately replays every
small-center fate.

A complete census covers 215,689 radial sources through width 12.
The normalized decision for each source is checked against a direct,
unaccelerated literal orbit: failure certifies finite survival, and
entry into the exact two-map growth equation certifies infinite
survival. Per-source decision digests bind all decisions, including
their traces, rather than only aggregate counts. All cycles found
in this census have p=1. The numbers of infinite radial sources at
widths zero through twelve are

    1,1,1,3,2,4,5,12,14,34,38,85,90.

Several exploratory approaches were weaker than the final theorem.

* Fixed-prefix temporal graphs at radii three through seven had
  settling delays 3,5,7,9,11 for their first one through five
  stationary pairs. These finite observations suggested a bounded-defect
  argument but were not used to extrapolate a general radius formula.
  The proof uses only the complete radius-three graph and (5).
* Exact inverse images of the old growth language, minimized after
  each map, had 21,79,677,4485,29047 states for entry bounds zero
  through four. The next construction was interrupted as it expanded.
  No stabilization or missing-language conclusion follows from that
  incomplete attempt.
* A direct finite scout through source width 16 found growth-language
  entry after at most five maps. That apparent small constant is
  false. The width-17 radial code 18759657 first enters the language
  after ten maps; its full literal trace is independently checked.
  Thus a short census cannot establish a universal transient bound.

The current theorem proves eventual finite-period growth, but still
leaves open whether a normalized cycle with p>1 exists. The earlier
two-map language has neither been shown universal nor superseded by
a claimed new longer-period family.

## 9. Reproduction and frozen predecessor

```sh
python3 scripts/certify_quaternary_auxiliary_normalization.py
python3 scripts/validate_quaternary_auxiliary_normalization.py
python3 -m unittest tests.test_quaternary_auxiliary_normalization
```

Implementation: [quaternary_auxiliary_normalization.py](../lychrelf/quaternary_auxiliary_normalization.py).
Independent checker: [validate_quaternary_auxiliary_normalization.py](../scripts/validate_quaternary_auxiliary_normalization.py).

The predecessor is `results/transport_checkpoint_verification.json`,
SHA-256 `26e9af7d4f08a2276aa75f7a023d6abef7d872e0b1493084646c12920d7d12d6`.
All 1212 non-overview predecessor bindings are rehashed and preserved.
Only new files belong to this package. The all-width implications are
written proofs supported by finite exact carry certificates; this is
not a proof-assistant formalization or an ordinary reverse-and-add
existence proof.
