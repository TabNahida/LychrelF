# Infinitely many valuation-three bases with early P1 extinction

## 1. Result and the corrected target

Uniform extinction of the length-one double-predecessor tail before
the first root return is false: the frozen actual fourth-entry witness
in base 3507 contains a complete triple predecessor of P1. Deleting its
outermost row already gives a complete double predecessor. The new
local and memory lemmas therefore need a restriction on the reference,
or a deeper coupled-row argument, before they can prove a global theorem.

This note proves a restricted theorem on infinitely many bases. Set

    N_k=7021*2401^k, k>=0,
    b_k=(N_k-7)/2, m_k=(N_k-9)/4.

Call k selected if some integer t>=0 satisfies the exact predicate

    179*N_k <= 1024*(3*4^t) <= 181*N_k.             (1)

There are infinitely many selected k. For every selected k, the complete
necessary double predecessor of P1 is empty before the first root return.
Every actual defined auxiliary-Q trajectory then satisfies

    S-depth>=d>=1 implies n>=2L+(2L-3)(d-1),         (2)
    L=696*7^(4k),

where n is its initial retained width and L is the number of radial
pairs in its primitive stationary word S. The exact minimum initial
width that can ever contain S is 2L, attained at time zero. Conditional
first entry takes at most three maps, loss followed by recovery is
impossible, and compatible positive S-block growth cycles are excluded.
The bound of three is not asserted sharp in each selected base.

Selection is an exact computable condition, not a claim about every k.
The first selected exponents through k=1000 are recorded by the companion.
The first is k=167, whose N has 1889 binary digits; the proof does not
enumerate its entire stationary word. These conclusions concern retained-
width auxiliary Q, not ordinary reverse-and-add. No new ordinary Lychrel
construction follows.

## 2. Arithmetic reference and the usable early segment

The frozen [prime-support family](odd-higher-valuation-arithmetic-pulse-obstructions.md)
and its [independent review](odd-higher-valuation-arithmetic-pulse-obstructions-review.md)
apply with a=4k+1, e=c=1. Thus each N_k is stationary-positive,
has exactly one critical site, of class A, and has the period L above.
Its exact dyadic valuation is v2(b_k+5)=3 because N_k=13 modulo 32.

Measure the relative spatial phase h from critical A. Its modular
coordinate is w_0=(3N-3)/4, followed by w_1=(N+3)/2. The root
coordinate is (N+5)/2, different from both because N>=7021. For h>=2,

    w_h = -3*(-2)^(h-2) modulo N.                  (3)

Put q=3*4^t and j=2t+2. Predicate (1) says that x=q/N lies in
[179,181]/1024. Necessarily t>=5: t<=4 gives q<=768, too small
for N>=7021. Up to phase j the unreduced magnitudes in (3) are at
most q. If any of those coordinates were the root, N would divide
the nonzero odd integer 2*(-3*(-2)^(h-2))-5. Its absolute value
is at most 2q+5<N. This excludes every earlier root visit.

At the five phases j,...,j+4 the exact representatives are

    N-q, 2q, N-4q, 8q-N, 3N-16q.                  (4)

Their normalized coordinate intervals, with denominator 1024, are

    [843,845], [358,362], [300,308],
    [408,424], [176,208].                           (5)

Every representative lies in (0,N), and none equals the root near
N/2. Thus the entire four-column window ends strictly before the
first root return.

The exact one-row reduction also requires ordinary interior reference
values 1<=r<=2m-1. This can be checked without assuming that absence
of the root is sufficient. From h=2 to j, even phases have
w=N-3*4^v and lie in class B, with r=2m+2-3*4^v. Odd phases
have w=6*4^v and lie in class C, with r=6*4^v-2. The largest odd
coordinate before j is q/2. The bounds (1) and N>=7021 place all
these r within the required range, including r_2=2m-1.
The classes in (4) are B,D,D,D,C. For D, r=w-3; for C, r=w-2.
The intervals (5) put every such value inside [1,2m-1]. There is
no second critical site in the family. Therefore the new exact seed
and one-row reduction are valid on the whole segment used below.

## 3. A sufficient window with the full earlier memory retained

At phase two the exact P1 double-product seed has outer states
(0,0,e,(m-1)/2), e=0,1, including all legal high-bit lifts. The
[memory theorem](odd-valuation-three-memory-window.md), separately
[reviewed](odd-valuation-three-local-memory-mathematical-review.md), gives

    |s_j|<=6j-11=12t+1=:S.

No absence of earlier boundary switches is assumed. At even phase j,
the actual reference is B. Complementing the local raw history gives
class C with coordinate q. The exact sufficient C-band is

    22N+8S+122 <= 128q <= 23N-4S+1,                (6)
    m>=9S+24, equivalently N>=36S+105.             (7)

Predicate (1) puts 128q at least 3N/8 above 22N and at least
3N/8 below 23N. Moreover,

    N >= (3072/181)*4^t > 16*4^t >= 432t+141
      =36S+105,                                  (8)

for t>=5. The final inequality holds at t=5, and multiplying its
left side by four preserves it when t increases by one. Under (7),

    3N/8-(8S+122) >= (44S-661)/8 > 0,
    3N/8-(4S-1)  >= (76S+323)/8 > 0,              (9)

since S>=61. Thus (6)-(7) hold, and every legal outer history is
extinct by j+4=2t+6. Exact inner-row deletion converts this back into
emptiness of the complete two-row product from the reset superset.
All actual complete-root predecessors are included in that superset.
Since the window occurs before the root return, Pre^2(P1)=empty.

The local criterion is deliberately independent of the older S<=80
arithmetic repair. Here S grows with t and can be arbitrarily large.
The stronger lower endpoint of the parity-free interval excludes the
exceptional exchange directly.

## 4. Why infinitely many exponents satisfy the integer predicate

Write N=4^u M with integer u=floor(log_4 N) and 1<=M<4. Predicate
(1) is equivalent to

    192/181 <= M <= 192/179, t=u-2.                (10)

Indeed q/N=3/(16M) for that value of t. The interval in (10) lies
strictly inside [1,4), and no other integer t can satisfy (1), since
multiplying q by four is much larger than its allowed ratio 181/179.

The fractional parts of

    log_4 N_k = log_4 7021 + k*log_4 2401           (11)

are dense on the unit circle. The step log_4 2401 is irrational:
a rational value r/s would imply 7^(4s)=2^(2r), contradicting unique
prime factorization. For completeness, the elementary density argument
uses the pigeonhole principle to obtain a nonzero multiple of the step
within any prescribed epsilon of an integer. Successive positive
multiples of that small clockwise or counterclockwise step form an
epsilon-net of the circle. Each tail of (11) is a translate of the
same dense positive orbit, so every nonempty open interval is visited
infinitely many times.

Apply this to the open interval
(log_4(192/181),log_4(192/179)). Every visit satisfies the non-strict
integer predicate (1). Hence selected k are unbounded, and so are the
bases and stationary periods in the theorem. This is an infinitude
proof; a finite list of selected exponents is only a reproduction control.
No unproved statistical assumption about leading digits is used.

## 5. From prefix extinction to every finite width

The frozen [valuation-three local theorem](odd-valuation-three-local-windows.md)
gives Pre^2(P2)=empty and Pre^3(P3)=empty. Section 3 adds
Pre^2(P1)=empty. The complete interval classification leaves only
S,P1,P2,P3 as penultimate words of a two-edge necessary chain into S.
In any four-edge chain into S, the penultimate word has three incoming
edges. Every nonstationary option is impossible, so that word is S.
This conclusion is unrestricted, not merely an avoiding-language bound.
It gives conditional first entry at most three from width at least 2L,
and stationary self-edge padding excludes loss followed by recovery.

For a source of boundary width M=2L-1, central reflection supplies
a complete necessary edge into its first width 2L image. First-entry
horizons one and two are excluded by the frozen universal short-boundary
lemma. The possible fourth horizon is excluded by the unrestricted
four-edge conclusion. At horizon three the nonstationary penultimate
word has a double predecessor. P1 and P2 have none, leaving only P3.
Its interval length is odd, so terminal first-carry parity is odd.
The actual source of the edge into P3 has width 2L and an empty center,
requiring equal inward first carries. This is a contradiction. Every
source of width 2L-1 therefore fails to enter S at every time, and
every smaller source would have to cross that width before entry.

The exact minimum initial width is thus 2L. The
[general boundary criterion](odd-higher-valuation-short-entry-review.md)
now applies with D=3 and B=2L. Its stripping coefficient 2L-3 is
positive. More explicitly, at first entry j<=3, removing the first
S block leaves residual initial width n'=n+j-2L<=n-(2L-3)<n.
S persists through any selected later occurrence because recovery is
impossible. Strong induction on n gives (2), including time zero.
An iterable compatible positive-block growth cycle would produce
unbounded S-depth at a fixed n and is excluded by (2).

The single-critical assumption matters at the finite-center step:
with two critical sites, two odd selected intervals can have even total
parity. No two-critical finite-width theorem is inferred here.

## 6. Computation and review boundary

The [producer](../scripts/certify_odd_valuation_three_mantissa_extinction.py)
saves a [certificate](../results/odd_valuation_three_mantissa_extinction_certificate.json);
the [separate-equation checker](../scripts/validate_odd_valuation_three_mantissa_extinction.py)
saves its [report](../results/odd_valuation_three_mantissa_extinction_validation.json).
Both are newly authored in this continuation; separate code paths do not
by themselves constitute a separate author's mathematical review.

```sh
python3 -B scripts/certify_odd_valuation_three_mantissa_extinction.py
python3 -B scripts/validate_odd_valuation_three_mantissa_extinction.py
```

The companion records the exact selected exponents through 1000 and
selected complete tail frontiers. It generates only the short segment
from critical A; it does not enumerate the enormous full root words.
The full prime-power arithmetic supplies their positivity, single site,
and exact periods. Complete raw controls check the implementation of
the local reduction and the extinction conclusion, not the infinitude
or all-width induction by finite extrapolation.

The complete two-row reconstruction checks 15192 normalized frontiers
and 30376 raw row-columns at k=167,276,398,507. It starts from all
eight raw seed stacks and retains every allowed carry choice. The
maximum raw frontier has sixteen stacks. Four corrupted certificates
are rejected. The exact selection through 1000 contains
167,276,398,507,616,738,847,969.

A reference-generation shortcut needed correction during implementation.
Raw fixed columns alone do not select the stationary branch: from A(k=0),
a raw-legal alternative leads to A(k=2m), outside the ordinary stationary
class range. The reconstruction now checks both the full raw column and
the independently established stationary class bounds. It never prunes
the inverse product using this reference-only restriction.

The independent arithmetic assessment supplied the usable-segment
coordinates (4), the root exclusion, the exact margin inequalities,
and the irrational-rotation criterion. The source theorems already have
separate mathematical reviews. Any additional new review and the final
reconstruction metrics are recorded separately in this continuation's
integration audit; this note does not presume them merely from a
successful computation.

All important failed routes remain explicit: base 3507 forbids universal
double-tail extinction; the S<=80 repair cannot cover unbounded phases;
and infinitude is obtained from the precise mantissa selection rather
than claimed for every prime-support family member. No inherited file
is changed by this package.
