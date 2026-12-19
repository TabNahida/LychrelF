# Stationary auxiliary rays in every odd base

## 1. Results and scope

For a retained-width base-b word `(c,n)`, define

    s=c+R_n(c),
    Q(c,n)=(s+R_n(s)+1,n+1), provided s<b^n.

Leading zeros are retained, and the empty source has Q(empty)=1 at
width one. This is the auxiliary map from
[nineteen-center padding](nineteen-center-padding.md), now considered
in every odd base.

For every odd integer b>=3, put N=2b+7. Then:

> The exact necessary stationary radial transducer for Q has an infinite
> path from a boundary root if and only if 5 is not a signed power of
> two modulo N.

Equivalently, its criterion is

    5 not in {+2^j,-2^j modulo 2b+7 : j>=0}.             (TQ)

In every base satisfying (TQ), an explicitly constructed root-return
word S gives both an exact finite-center padding identity and a robust
one-pair-loss buffer. In particular, all odd bases b=9 modulo10 satisfy
(TQ), as do all bases b=5 modulo34 and b=43 modulo62. Base five already
has such a ray, although the ordinary compressed plateau P has no
stationary radial ray in any odd base.

These are statements about Q, its necessary stationary transducer, and
arbitrarily long finite continuations. They do not prove indefinite
survival of any one finite seed. An additional exact embedding is needed
to transport Q behavior into P; the frozen base-nineteen construction
supplies one such embedding, but it is not asserted here for every base.
No ordinary Lychrel number is established.

The implementation is [auxiliary_stationary_rays.py](../lychrelf/auxiliary_stationary_rays.py).
The classification of even-base Q rays is outside this note's scope.

## 2. The local relation is unchanged; the roots are different

The local five-coordinate relation is the one already derived and
independently certified in
[stationary arithmetic classification](stationary-arithmetic-classification.md).
Write a stationary edge as

    (c,d,e,f,k) --s/s--> (c',d',e',f',k').

Here c,d are the low and high first-addition carries, e,f the analogous
second-addition carries, and k the pending high output digit. Its column
equations are

    u=s+c-b*c',          v=s+d'-b*d,
    t=u+v,
    a=t+e-b*e',          k'=t+f'-b*f,
    a+k=s.

Every carry is a bit and u,v,a,k,k' lie in 0 through b-1. For P the
roots were `(1,0,0,f,f)`. For Q they are instead

    (0,0,1,0,0),        (0,0,1,1,1).                  (1)

Both still satisfy c+e=1. Stationarity gives

    v+k+1=b*(c'+e'),

so this invariant propagates exactly as in the frozen proof. In
particular,

    v=b-k-1,
    s=b*(1+d)-k-1-d'.                                 (2)

The different roots are not a superficial substitution: they change the
modular orbit being tested and replace the ordinary P obstruction by a
different arithmetic criterion.

## 3. Odd-base live states and the new modular starting point

Write b=2m+1, with m>=1. The frozen all-parameter live-state table gives:

| Class | State | Pending-digit range | Modular coordinate w |
|---|---|---|---|
| A | (0,0,1,1,k) | 0<=k<=m | k+2m+6 |
| B | (0,1,1,0,k) | m<=k<=2m | k+2m+8 |
| C | (1,0,0,1,k) | 0<=k<=m | k+1 |
| D | (1,1,0,0,k) | m<=k<=2m | k+3 |
| E | (0,0,1,0,m) | k=m | 3m+7 |
| G | (1,1,0,1,m) | k=m | m+2 |

The coordinate is

    w=k+(b+3)c+d-f-b-1 modulo N,    N=4m+9=2b+7.       (3)

The transient classes R=(1,0,0,0,0) and T=(0,1,1,1,b-1)
have only dead successors. Their duplicated coordinates cannot furnish
an infinite alternative. The exceptional states E and G also have only
dead successors in odd bases. They will be called traps.

The carry-zero Q root in (1) is dead, because its flags are those of E
but k=0 differs from the unique live value m>=1. The other Q root is
A(k=1), with coordinate

    w0=b+6=2m+7=(N+5)/2.                              (4)

The six displayed classes have distinct coordinates. The only missing
residues are 0,b+3,b+4.

For ordinary states A,B,C,D, every edge with c'=d obeys

    F(w)=-2w modulo N.                                (5)

Here F denotes only this modular permutation; it is not the raw core
map. The frozen proof establishes (5) directly from the column
equations, with no finite-base cutoff. The only c'!=d alternatives
that can lie on an infinite path are the self-loops at C(k=0), w=1,
and B(k=b-1), w=-1.

## 4. Every represented ordinary modular successor is a legal edge

Necessity of (5) alone would not prove existence of a stationary ray.
The following verifies the missing sufficiency direction for odd bases.

The images of the ordinary coordinate intervals under F are:

| Source | Range containing F(w) | Carry c' of any represented target |
|---|---|---:|
| C | 2m+7 through 4m+7 | 0 |
| D | 3 through 2m+3 | 1 |
| A | 2m+6 through 4m+6 | 0 |
| B | 2 through 2m+2 | 1 |

Only alternating residues in each interval are attained; the intervals
are enclosures. Any represented target in its enclosure satisfies
c'=d. Let that target's high carry be d'. Choose the input by (2).
Then

    u=b-k-1+c-d',      v=b-k-1,
    a=b*(1+d)-2k-1-d'.                                (6)

The high first-addition digit v is legal. The only potential failures
of u's range are C(k=0) and B(k=b-1). Their modular successors are
respectively B(k=b-2), forcing d'=1, and C(k=1), forcing d'=0. These
choices make u legal.

For A and C, the only potential negative a occurs at k=m with d'=1.
But A(k=m) maps to A(k=0), and C(k=m) maps to A(k=1), both forcing
d'=0. For B and D, the only potential a>=b occurs at k=m with d'=0.
Their successors are D(k=b-2) and D(k=b-1), both forcing d'=1.
Every remaining endpoint is immediately within range. Thus 0<=a<b,
and s=a+k consequently lies in 0 through 2b-2.

Finally the modular identity implies

    t+f'-b*f = k' modulo N.

Since u,v are legal, the difference between the two sides lies in
[-2b+1,2b-1], strictly inside (-N,N). Congruence therefore implies
exact equality. This proves the high second-addition digit is legal,
and all column equations hold. The argument includes b=3.

Hence an ordinary modular orbit that avoids traps and missing residues
is an actual stationary carry path, not merely a modular possibility.

## 5. Trap order, optional self-loops, and the complete criterion

Put g=m+2=(N-1)/4. The two traps have coordinates g and -g. They obey

    F^2(g)=-1,        F^2(-g)=1.

Their first successors are exactly the missing residues b+4 and b+3.
Because N is odd, F is a permutation. Starting at w0, a forward orbit
cannot first encounter a missing nonzero residue without having passed
through a trap. Zero is unreachable from the nonzero root.

Could a path use a self-loop at 1 or -1 before encountering a trap?
No. Reaching either loop at time at least two requires its trap two
steps earlier. A loop cannot be reached at time zero or one: w0=b+6
is neither 1 nor -1, and it differs from the unique first successors
b+3,b+4 of the traps. These statements hold also at b=3. The transient
R and T choices terminate and supply no escape.

It follows that a stationary infinite path exists exactly when the
F orbit of w0 avoids both traps. In that case the orbit stays entirely
in ordinary states, every edge exists by Section 4, and the finite
modular orbit returns to w0.

Using 4w0=10 modulo N and 4g=-1 modulo N, a trap encounter is equivalent
to

    10*(-2)^t = +/-1 modulo N
    iff 5*(-2)^(t+1) = +/-1 modulo N.                  (7)

The signed powers of -2 and the signed powers of 2 are the same finite
multiplicative subgroup. Equation (7) has a solution exactly when 5
belongs to that subgroup. If 5 is not invertible modulo N, it cannot
satisfy (7), which is consistent with the same criterion. This proves
(TQ) without any primality assumption on N.

The avoidance argument establishes a pure root return whenever a ray
exists. Unlike the even-base auxiliary problem, there is no additional
positive case obtained by reaching a critical self-loop after a transient
head: in odd bases its necessary trap would already have stopped it.

## 6. Infinite sufficient progressions and examples

If 5 divides N, the orbit of w0 consists of multiples of five, while
the traps are units modulo N. Therefore b=9 modulo10 always satisfies
(TQ). Equivalently, a signed power of the unit two cannot equal the
nonunit five modulo N. This proves the initially suggested family. For b=10a+9, write
N=5(4a+5). Dividing its root coordinate by five gives the unit
`(4a+6)/2` modulo `4a+5`, so the ordinary root-return period is exactly
the multiplicative order of -2 modulo `4a+5`. This explains the changing
periods without guessing a universal short block.

A more general sufficient condition is an odd divisor d of N for which
5 is absent from the signed powers of two modulo d. Applying it to
17 and 31 gives two unit-case families:

* b=5 modulo34: N is divisible by 17, whose powers of two are
  `{1,2,4,8,16,15,13,9}`; signing adds no new values, and five is absent.
* b=43 modulo62: N is divisible by 31, and the signed powers are
  `+/-{1,2,4,8,16}`, again excluding five.

The complete criterion is stronger than these sufficient progressions.
Examples of ordinary root-return patterns are:

| Base | N | Pattern S, outside inward |
|---:|---:|---|
| 5 | 17 | 3,2,3,6,5,6,5,2 |
| 9 | 25 | 6,12,10,4 |
| 13 | 33 | 10,16,17,15,6 |
| 19 | 45 | 16,23,9 |
| 49 | 105 | 46,53,38,67,60,24 |

Bases three and seven fail (TQ), by their signed-power groups modulo
13 and 21. The base-nineteen pattern recovers the frozen auxiliary
block exactly.
A uniform three-pair pattern for b=9 modulo10 does not follow: the
ordinary modular return period varies with the base. For example bases
9,19,29 have periods 4,3,12. The modular construction, rather than an
extrapolation of the base-nineteen period, supplies the all-base result.

## 7. Exact padding for every positive odd base

Fix a base satisfying (TQ), and let S=(s_0,...,s_(L-1)) be its ordinary
root-return pattern. Such a base is at least five. For a center c of
width n, S[c] denotes any exterior digit split realizing those opposite
sums around c. All equalities below preserve radial sums and the literal
residual center; they do not require a chosen exterior split to return.

Let K=b^L and form the uncarried sum polynomials

    U=sum s_i*b^i,       V=sum s_i*b^(L-1-i).

The root return gives these exact normalized-block identities:

    0<=U,V<K,
    U+R_L(V)+1 = K+D,                  0<=D<K,
    V+R_L(U) = b*J,                    0<=J<K,          (8)
    D_i+J_(L-1-i)=s_i.

To see every boundary condition in (8), close the root-return path on
an empty center. Both first-addition inward carries are zero at the
returning root, so they agree at the center and force U,V to fit width L.
Both second-addition inward carries are one, so they too agree. The low
second-addition block therefore has one outgoing carry, giving K+D.
The pending central output digit at the returned root is one; the high
block, including that incoming carry one, consequently has low digit
one. Subtracting that carry gives V+R_L(U)=bJ. The emitted stationary
pairs give the last equation. This uses compatible finite-center carry
boundaries, rather than inferring a finite word from an unclosed ray.

The predecessor of A(k=1) on its ordinary modular orbit is C(k=m),
where m=(b-1)/2. By (2), the final input symbol is s_(L-1)=m. Its low
second-addition output digit is zero, since a+k=s and k=m. Thus

    V mod b=m,        highest digit of D=0.             (9)

For an arbitrary center, let M=b^n and write

    e,h=divmod(c+R_n(c),M),       e in {0,1}.

The first full addition has normalized blocks U,h,V+e. These all fit:
V's low digit m absorbs e without any carry propagation. Hence the
exterior Q map always exists, even if the inner Q map fails. Moreover,

    R_L(V+e)=R_L(V)+e*b^(L-1).

Using (8), the low output is D+e*b^(L-1), still below K by (9), and
the remaining blocks give the exact identity

    Q(S[c])=(s_0,...,s_(L-2),s_(L-1)+e)
                [h+R_n(h)+1+e*M].                    (10)

The output center has width n+1 and fits that width: its value is at
most 3M-1<bM. Empty centers have e=0,h=0 and give center one.

When the inner map is defined, e=0, so (10) becomes

    Q(S[c])=S[Q(c)].                                  (11)

When the inner map fails, its surrounding block still succeeds and
changes only its last pair sum by one. Thus (11) is an exact identity
on the inner domain, but source-domain equivalence is false. The
base-nineteen two-branch identity is the b=19 instance of (10).

Repeated use of (11) lifts any fully verified center growth cycle to
arbitrarily many additional S blocks. As in the frozen base-nineteen
argument, that would be sufficient for one finite Q seed to survive
forever. No such cycle is supplied by this stationary classification.

## 8. A robust one-pair-loss buffer

The root cycle has no input s=b-1. For b>=5, A(k=0) has successor
B(k=b-3), forcing input b-2 rather than b-1; D(k=b-1) has successor
C(k=2), forcing input b rather than b-1. The other states follow
immediately from the legal low first-addition digit and (2).
Its initial input is b-2 for b=5 and b-3 for every other positive odd
base (which is at least nine), so an exterior Q step always exists.

Second-addition sums t can be critical, t=b-1. Substituting c'=d gives
`t=2b-2k-2+c-d'`. The parity of its equality to b-1 leaves the
candidates A(k=m,d'=0), C(k=m,d'=1), B(k=m,d'=0), and D(k=m,d'=1).
The forced successors from Section 4 exclude the C and B candidates.
Thus only A(k=m) and D(k=m) are critical. The first is followed by A(k=0).
At this following pair, even an uncertain inward first carry gives
second sum 2b-4 or 2b-3, both forcing the second carry one for b>=5.
The second is followed by D(k=b-1), where the two possible sums are one
or two, both forcing second carry zero. No critical run can transmit
an unknown center carry beyond the last discarded pair.

With K prescribed pairs from the periodic ray, all first-addition high
carries are fixed by their noncritical input sums. The sums t through
depth K-2 are then fixed. Their second-addition high carries are fixed
immediately unless t=b-1; the following forcing pair resolves each such
case even if it is the last known pair. The low carries start at zero
and one and are fixed by forward addition. The outer second sum always
forces terminal carry one, matching the live root in (1): even with an
unknown inward first carry it is six or seven at b=5, and 2b-6 or
2b-5 at every larger positive odd base.

Consequently the first K-1 output pair sums equal the same stationary
prefix. For K=1 only existence of the map is needed. Induction gives:

> Every finite word whose first K opposite sums match the periodic
> root-return pattern completes at least K Q maps, for arbitrary legal
> digit splits and arbitrary finite center.

Increasing K changes the finite seed. The statement proves unbounded
finite durations and does not exchange the quantifiers to obtain one
seed of infinite duration.

## 9. Discovery, validation, and limits

The initial b=9 modulo10 conjecture was recovered as the nonunit case of
(TQ). The stronger criterion came from changing the root coordinate
from the frozen P value two to (N+5)/2. Keeping the old root or invoking
the old odd-base exclusion directly would produce the wrong conclusion.

Complete fixed-ray graphs for the 100 odd bases 3 through 201 agree
with (TQ); 58 are positive. For each positive base, the complete phase
graph on its periodic input was also closed with all outputs retained.
Every incorrect-output edge has no successor on the next required
input, confirming one-pair loss in that finite census. The fixed graphs
contain 12,998 states and 12,914 edges in total; the positive phase
graphs contain 8,132 states and 8,132 edges. Literal controls in bases
5,9,13,19,29,49 check 120 padding instances (84 nonoverflow and 36
overflow), including empty centers and both extreme exterior splits.
Another 72 finite inputs replay all 352 maps guaranteed by their
prescribed-prefix bounds. These bounded
graphs are implementation controls, not substitutes for Sections 4-5
or the all-parameter buffer argument.

Base five is a useful boundary control: its cycle contains two critical
second-addition sums, so a claim that every second sum is noncritical
would be false. Their following forcing pairs are needed in Section 8.
A necessary stationary ray by itself does not settle the finite-center
problem, and a one-sided padding identity does not preserve failure of
its inner source domain.

This work leaves even Q rays to a
[separate classification](auxiliary-even-stationarity.md). The
[growth-return analysis](auxiliary-growth-returns.md) now excludes
base-nineteen S-growth cycles at every finite center width, so increasing
that search's width cannot supply the missing finite witness. Repeatable
finite-center growth cycles in other positive odd bases remain open.
A separate base-four all-ones construction does give an actual infinite
finite-seed Q orbit; it does not provide an ordinary Lychrel number or
settle this odd-base center problem. Which additional bases admit an
exterior embedding of Q into an ordinary compressed plateau also remains
open.

## 10. Reproduction and predecessor preservation

The new module provides `positive_odd_base`, `modular_orbit`,
`root_cycle`, `padding_constants`, the complete `fixed_graph` and
`buffer_graph`, and literal retained-width `q_step`. It reuses the
frozen local transition relation; it does not modify that relation or
its P roots. Reproduce the stated finite controls from the repository
root with:

```python
from lychrelf.auxiliary_stationary_rays import census, literal_controls

records = census(201)
assert len(records['fixed_graphs']) == 100
assert len(records['positive_cases']) == 58
print(literal_controls())
```

The complete reproducible package is generated and independently checked
with:

```sh
python3 scripts/certify_auxiliary_stationary_rays.py
python3 -m unittest tests.test_auxiliary_stationary_rays
python3 scripts/validate_auxiliary_stationary_rays.py
```

The [compressed certificate](../results/auxiliary_stationary_rays_certificate.json.gz)
binds this document, the module, producer, independent validator, tests,
frozen mathematical dependencies, and predecessor. The
[validation report](../results/auxiliary_stationary_rays_validation.json)
records the graph and literal-control totals in Section 9. The validator
imports no producer arithmetic, transition helper, modular orbit helper,
or SCC helper. It enumerates all sixteen inward carry-bit choices from
the digit equations, closes the fixed and unrestricted-output phase
relations, verifies each SCC by forward and backward reachability and
strict condensation ranks, and separately rebuilds modular decisions,
root cycles, normalized blocks, and literal word arithmetic.

Nine exact affine coordinate identities and the three sufficient
progressions are also checked without sampling the base parameter.
The remaining all-parameter endpoint, trap-order, block, and critical
carry arguments are the written proofs above. Tests cover base five's
critical second sums, empty centers, actual inner-domain failure, and
deliberately corrupted roots, edges, components, trap indices, padding
constants, and theorem scope. Passing finite tests does not replace the
unbounded arguments.

The frozen predecessor is
`results/center_padding_checkpoint_verification.json`, SHA256
`d16b0745cce38d2dfbd1b7d871aa47380bc08061bb2de1f874d6f41889623e62`.
Its 1,127 non-overview bindings remain unchanged. The new proof and
module are additions; the all-base theorem is the argument above,
not a finite graph census or a solver status.
