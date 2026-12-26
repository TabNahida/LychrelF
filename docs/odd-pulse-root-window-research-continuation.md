# Root windows, signed carry memory, and uniform extinction in an infinite odd-base family

**English** · [简体中文](odd-pulse-root-window-research-continuation.zh-CN.md) · [Topic index](topics.md)

## Abstract

We continue the analysis of an isolated carry pulse in retained-width
auxiliary reverse-and-add. The main result is uniform extinction of the
incoming-superset first-site pulse for every base

    b=(1781^k-7)/2,  k>=1,  k=1 modulo four.

The proof includes all earlier ordinary and exceptional carry contacts.
An eight-state potential bounds the accumulated signed exceptional
correction. A compulsory even-phase signed-root visit requires a larger
memory than any path from the pulse seed can have. These inequalities
contradict one another uniformly, without constructing the large root
word or computing the visit phase. Imported prefix reductions then give
a third-row normalized reset and exclude every fourth avoiding chain in
the complete necessary L-pair inverse-prefix relation for this family.

The broader odd-base problem remains open. Exact quotient formulas express
formal root memory as base-four digit counts. At odd-phase root visits,
explicit local raw survivors can have arbitrarily large windows, even on
qualifying reference cycles. These witnesses satisfy absolute memory
bounds and a common residue class, but neither their membership in the
new centered correction band nor their reachability from the actual
pulse seed is established. We also prove recovery of full carry fibers
after two interior targets and resolve a threshold-family arithmetic case
using an odd-order divisor, obtaining 809 infinite congruence classes.

This is a standalone continuation of the repository's
[scalar-memory paper](odd-pulse-scalar-research-paper.md), whose historical
claims remain unchanged. No novelty claim is made. All dynamics and
scope restrictions are defined below; the result is not an ordinary
reverse-and-add Lychrel existence theorem.

## 1. Three levels of description

### 1.1 Ordinary reverse-and-add and the auxiliary map

For an integer base b>=2, ordinary reverse-and-add is

    T_b(n)=n+reverse_b(n),

where reverse_b uses the canonical digit representation of n. A Lychrel
seed never reaches a palindrome under iteration; an initially palindromic
seed counts as a palindrome at time zero. A finite computation without
a palindrome does not prove this infinite property.

The present work concerns a different map. A retained word (c,n) has
0<=c<b^n and exactly n digits, including leading zeros. Let R_n reverse
those n digits. The auxiliary map is

    v=c+R_n(c),
    Q_b(c,n)=(v+R_n(v)+1,n+1), provided v<b^n.       (1)

It has two additions, an extra one, retained reversal, and a domain
condition. Results about (1) do not transfer to T_b without a separate
embedding and continuation argument.

### 1.2 The necessary radial prefix relation

A radial symbol is the sum of two digits at matching distances from the
outside. A length-L radial word specifies L such pairs, with symbols in
[0,2b-2]; it need not specify individual digit splits or a finite center.

For Q_b, a raw carry row is (a,d,e,f,p), with four Boolean carries and a
pending digit 0<=p<b. Reading required output y and emitting radial input
x gives next bits (A,D,E,F) and digit p' through

    u=x+a-b*A,             v=x+D-b*d,
    low=u+v+e-b*E,         p'=u+v+F-b*f,
    y=p+low.                                           (2)

The intermediate values u,v,low,p' must lie in [0,b-1], and x must
lie in [0,2b-2].
The two exterior roots are (0,0,1,0,0) and (0,0,1,1,1).

Write U in Pre(V), or U -> V, if a complete length-L raw path from either
root reads V and emits U, permitting all terminal carries. This is the
complete necessary L-pair inverse-prefix relation. Every actual map with
enough source width supplies such an edge; the converse can fail because
a compatible finite center may not exist. Iterated Pre retains this
necessary-relation meaning.

An inverse stack has one such row per predecessor step, with each row's
emitted symbol feeding the next row. A fourth avoiding chain considered
here is a complete necessary chain

    W4 -> W3 -> W2 -> P -> S,  P!=S,                 (3)

into the stationary radial word S. Excluding (3) is a statement about
this fixed-prefix relation. It does not automatically bound entry from
arbitrarily short retained words or prove unrestricted Q_b termination.

### 1.3 Stationary coordinates and the remaining pulse

Set b=2m+1 and N=2b+7=4m+9. The stationary carry classification conjugates
ordinary stationary transitions to

    w -> g*w modulo N,  g=-2.

The root coordinate is R=5/2, and the critical coordinates are -3/4 and
3/4. Fractions denote modular inverses of powers of two. A reference
first-carry pair (c,d) and normalized value r satisfy
2w=2r+c+2d+3 modulo N. For canonical ordinary coordinates the decoding is

| Class | (c,d) | r in terms of w |
| --- | --- | --- |
| A | (0,0) | w-2m-6 |
| B | (0,1) | w-2m-7 |
| C | (1,0) | w-2 |
| D | (1,1) | w-3 |

The corresponding coordinate intervals are [2m+6,3m+6],
[3m+8,4m+8], [1,m+1], and [m+3,2m+3], respectively. A base is
stationary-positive precisely when 5 is absent from the signed powers
of two modulo N. This imported theorem includes raw digit legality;
it does not merely identify a modular orbit.

We consider positive root cycles with exactly two critical sites i1<i2
and v2(b+5)=2. Thus m=3 modulo four and m>=27. Both 3 and 5 are units
modulo N: their root and critical coordinates lie in the same orbit and
have equal gcd with N, while those gcds divide 5 and 3 respectively.
Let L=ord_N(-2), P=L/2. The imported arithmetic gives

    g^P=-1,  P=2 modulo four,  L=4 modulo eight.     (4)

The critical separation is P. Complement the reference if necessary so
that the first critical site becomes A, and measure relative phase t
from it. Write J=P-2, corresponding to absolute boundary B=i2-2.

The [pulse-memory reduction](odd-pulse-memory.md) proves that any failure
of a third-row normalized reset at B must come from the first-site
length-one pulse. Its complete four-column image is contained in the
certified raw seed at relative phase two. The inner row can then be
removed exactly throughout the reference-interior interval through J.
The remaining outer seed is

    (1,0,e,f,(m-1)/2-e+f),  e,f in {0,1}.            (5)

It is a sound incoming superset. Equality with the actual root-reachable
seed is not required below. Emptying the whole superset proves more than
is needed for the reset.

## 2. The raw normalized law and its integer lift

Normalize a raw row by rho=p+e-f. Equation (2) gives

    rho+rho'=y+(b+1)z,  z=E-f.                       (6)

Every legal raw edge has rho'=tau_b(y-rho), where tau_b exchanges -1
and b and fixes 0 through 2m. Arguments outside [-1,b] have no edge.
The two exchanges are genuine legal carry events, not values that may
be discarded by an interior approximation.

Before a first value in {-1,0,2m,b}, the scalar recurrence is an exact
existence quotient: all values share a residue modulo m and there are
at most two occupied levels. Interior fibers contain both second-carry
bits. After a boundary, that scalar existence assertion is unavailable
without further conditions. The raw law (6), however, remains necessary
on every actual path.

Let the stationary reference be (c,d,r), with next high carry D and
normalized value r'. The exact reference recurrence is

    r'=2m(1+d)-2r-c-D+2d.                            (7)

After deletion of the inner row, the outer row reads C or C+m, where

    C=3m+1-md-r-c-D             at even t,
    C=m-1-r+(3m+2)d             at odd t.            (8)

Writing S=r+r', subtraction gives C-S=mK+epsilon, with

| Relative parity | K | epsilon |
| --- | --- | --- |
| even | 1-3d | 1-2d |
| odd | d-1 | c+D-1 |

In particular |epsilon|<=1. Assign integers s,h to each raw path by

    2rho=2r+s+h*m,  s_2=1, h_2=-3.                 (9)

Both are odd. If the selected output is C+beta*m, beta in {0,1},
substitution of (8)-(9) in (6) proves the exact pathwise updates

    s'=-s+2epsilon+4z,
    h'=2K+2beta-h+4z.                               (10)

These equations do not make arbitrary formal choices of beta and z legal.
They annotate actual raw paths, including all boundary histories.

Let s_t^0 be the reference memory with every z set to zero. Then

    |s_t^0|<=2t-3,
    s_t=s_t^0+4Z_t,
    Z_t=sum_(j=2)^(t-1) (-1)^(t-1-j)z_j.            (11)

The common class modulo four is preserved even when distinct histories
have different integer memories. The earlier bound |s_t|<=6t-11 follows
immediately from (10). The sharper bound needed for the main theorem
retains the signs of the exceptional corrections.

## 3. An eight-state potential for all exceptional histories

**Theorem 1.** Every legal outer path from (5), within the pulse-tail
interval, satisfies

    |Z_t|<=floor((t-2)/3),
    |s_t|<=F(t):=2t-3+4*floor((t-2)/3).             (12)

**Proof.** The inner-row output formula can also be written

    C=(r'-a-D_inner)/2+b*d_inner,  1<=r'<=2m-1.

Its first term is an integer in [0,m-1]. Thus C lies in [0,m-1] or
[2m+1,3m], and neither C nor C+m equals 2m.

A switch z=1 forces target rho=b, source f=0, and y=rho_source-1.
The lower digit is e-1, so source e=1. A switch z=-1 forces target
rho=-1, source f=1, and lower digit b+e-1, so source e=0.
At rho=b the complete legal second-carry/pending fiber is
(e,f,p)=(1,0,2m); at rho=-1 it is (0,1,0).

Two consecutive exceptional switches would require an output in
{2m,-2,4m+2}. The middle output 2m is omitted by the alphabet, and the
other two are outside the legal range. Consequently a switch is always
followed by a zero-switch column. Retain the low second carry e and
classify rho as normal N, positive exceptional P, or negative exceptional M.
Every actual path lies in the following necessary transition graph:

    N,e -> N,E, z=0, with either E;
    N,1 -> P,1, z=1;
    N,0 -> M,0, z=-1;
    P,1 -> N,0, z=0;
    M,0 -> N,1, z=0.                                (13)

Ordinary boundary values 0 and 2m are included in N. Their digit
restrictions can remove edges but cannot add edges to (13).

The initial columns t=2,3 have no switch. Their successive scalar values
are (m+5)/2 and {(m-15)/2,(3m-15)/2}, all interior for m>=27. Start at
phase four with Z=0. Put n=t-4, p=n modulo two, and A_n=(-1)^n Z_(n+4).
An edge contributes Delta=(-1)^(p+1)z. Assign the potential

| p | N,e=0 | N,e=1 | P,e=1 | M,e=0 |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 0 | 1 | 2 | -3 |
| 1 | 1 | 0 | -3 | 2 |

For each of the 16 directed edges of (13), direct substitution gives

    3Delta-1<=V(target)-V(source).

The initial potential is zero or one and the maximum final potential
is two. Telescoping yields 3A_n-n<=2. Complementing e and exchanging
P with M preserves the graph and reverses every z, proving the same
inequality for -A_n. Hence |A_n|<=floor((n+2)/3), which is (12).
Phases two and three have zero correction and satisfy the same bound.
Finally combine with (11). This proves the theorem for all raw histories,
without using post-boundary scalar equivalence. QED.

The same proof confines memory to the centered band

    s_t in s_t^0+4[-kappa_t,kappa_t],
    kappa_t=floor((t-2)/3).                          (14)

There are at most 2kappa_t+1 candidate memories. For each, odd h gives
at most three rho values in [-1,b]. Therefore the full normalized
frontier has at most 24(2kappa_t+1) rows, and the raw frontier at most
48(2kappa_t+1). These are bounds after endpoints; before a first boundary
the sharper sixteen-normalized-row bound remains available.

## 4. The compulsory signed-root visit and a two-column barrier

The root-membership hypotheses put both R and -R on the critical orbit,
separated by P. Exactly one lies in its first half-arc. Its relative
phase t obeys

    7<=t<=P-4.                                      (15)

For completeness, the reference coordinate is w_0=-3/4, w_1=3/2, and
w_t=-3g^(t-2) for t>=2. Equality to a signed root at phases zero through
six would make N divide a nonzero integer of absolute value at most 101.
At phases P-1,P-2,P-3 the coordinates are -3/8,3/16,-3/32; equality
would give an obstruction of size at most 83. Since N>=109, none is
possible. This proves (15), without any orbit-distribution assumption.

The phase parity matters. Let $H=\langle g\rangle$ and $K=\langle4\rangle$. Here $K$ has index two
in H and contains -1. The signed-root equation gives

    t even iff 10 belongs to 3K,
    t odd  iff 5 belongs to 3K.                     (16)

The alternatives are exclusive because 2 is in H but not K.

**Theorem 2.** If the signed-root visit has even relative phase, every
raw path surviving its preceding column and its root column must have

    |s_t|>=m-6.                                     (17)

**Proof.** First orient to +R. Its reference is (c,d,r)=(0,0,1).
The preceding reference has coordinate -5/4=(N-5)/4=m+1 and is
(1,0,m-1); the next reference is (0,1,2m-3). Formula (8) gives
preceding outputs {0,m} and root outputs {3m-1,4m-1}.

For any preceding raw source in [-1,b], endpoint exchange shows that
the root-layer target must lie in {0,...,m+1} union {b}. To survive
the next column, a value in [0,m+1] must be at least m-2. Therefore
survival requires

    rho_t in {m-2,m-1,m,m+1,b}.                      (18)

At r=1, equation (9) gives s=2rho-2-h*m with h odd. The minimum
absolute values for the five entries of (18) are respectively
m-6,m-4,m-2,m,m. This proves (17). Complementation sends
(rho,r,s,h) to (2m-rho,2m-r,-s,-h), proving the same result at -R.
No earlier boundary exclusion is used. QED.

The preceding column is indispensable. Before a first boundary its
outputs {0,m} force lower occupancy at +R, and the root column kills
that occupancy except at two boundary-producing residues. A hypothetical
forward restart with full occupancy can instead exhibit F -> U -> F.
That restart omits the column which prevents its incoming occupancy.

Combining Theorems 1-2 gives a general sufficient criterion for qualifying
even-visit instances:

    F(P-4)<m-6.                                     (19)

Since F is increasing, (19) empties the tail by t+1<=P-3=J-1.
The criterion is not asserted necessary for extinction.

## 5. Uniform extinction for N=1781^k

**Theorem 3.** For every k>=1 with k=1 modulo four, put

    u=1781^(k-1), N=1781^k, b=(N-7)/2,
    m=(1781u-9)/4, L=204u, P=102u.                  (20)

The complete incoming-superset pulse (5) is empty strictly before J=P-2.
Consequently its third-row normalized reset holds at absolute B=i2-2,
and Pre^3(P_(0,1)) is empty in the necessary L-pair relation.

**Arithmetic premises.** The composite number 1781 factors as 13*137.
The exact local orders of -2 are 12 and 68; at the squared primes their
powers are 1+3*13 and 1+95*137, respectively. Binomial expansion lifts
these orders to 12*13^(k-1) and 68*137^(k-1). Their gcd is four, so CRT
gives L=204*1781^(k-1). The local logarithms of 3/5 are 1 modulo 12
and 13 modulo 68. Principal-unit lifting preserves these congruences,
and compatible CRT logarithms therefore give

    g^e=3/5 modulo N, e=1 modulo four.

Also 2^68=1 and 5^68=-1 modulo 137. This excludes 5 from the signed
powers of two for every k, proving positivity. The halfway power is -1,
so exactly two critical coordinates occur. These all-exponent deductions
are proved in the [arithmetic family note](odd-prime-power-families.md).

Since 1781=5 modulo 16, k=1 modulo four gives N=5 modulo 16 and
v2(b+5)=2. The critical A phase from the root is e-1, hence even;
the D phase differs by even P. The two signed roots have original phases
zero and P. Measured from whichever critical site occurs first, their
phases remain even. Complementing a first D site only interchanges signs.
Thus Theorem 2 applies to the compulsory visit from (15).

**Extinction proof.** Exact evaluation of the upper bound gives

    F(P-4)=204u-11+4*floor((102u-6)/3)
           =340u-19.

The lower-bound margin is

    (m-6)-F(P-4)
      =(1781u-33)/4-(340u-19)
      =(421u+43)/4 >=116.                            (21)

It is positive already at u=1. A surviving raw path would have both
|s_t|<=F(t)<=F(P-4) and |s_t|>=m-6, contradicting (21). The pulse
is empty by t+1<=P-3=J-1. Earlier exceptional histories were included
in Theorem 1, and no root-word enumeration is needed. QED.

The result permits a long initial transient. The frozen logarithmic
prefix theorem proves nonemptiness through any fixed phase for sufficiently
large members of this same family. Its lower bound grows logarithmically
in m, while the present upper bound grows with P. There is no conflict
and no base-independent extinction delay is claimed.

### 5.1 Reset and fourth-avoidance corollaries

The imported history reduction partitions the word emitted by the first
inverse row of a stationary-prefix stack into S, a first-site length-one
pulse, or a first-site length-two pulse. In the S sector the existing
two-row reset applies to the other two rows. The length-two sector dies
by i1+5. The only remaining length-one sector is contained in (5), now
uniformly empty before B. Thus every depth-three stack surviving to B has

    rho_0(B)=rho_1(B)=rho_2(B)=r_B.                   (22)

This uses containment in an incoming superset, not equality with its
reachable states.

The word P_(0,1) equals S up to B. Complementing the second site to A,
(22) gives each row the value (7m+3)/4. The frozen local calculation
starts with all 4096 triples having those normalized values and arbitrary
carry bits; all die in the seven-column length-one window. It follows
that Pre^3(P_(0,1)) is empty. Its previous first-site and length-two
exclusions remove every other nonstationary interval selection from (3).
This proves the stated fourth-avoidance conclusion within the necessary
L-pair relation. The complete composition is recorded in the
[family extinction theorem](odd-pulse-family-extinction.md).

## 6. Exact root memory as a base-four digit statistic

The main family proof uses a magnitude estimate. For other bases the
exact formal value may be more useful. At even phases put u_t=s_t^0-2d_t.
The two-step reference recurrence gives

    u_(t+2)-u_t=4(2d_t-1),  u_2=-1,
    d_t=floor(4w_t/N) modulo two.                   (23)

Thus u is a signed parity count of base-four digits. Let ell(X) count
odd digits of a nonnegative integer X in base four. The first n digits
of 3/N form B_n=floor(3*4^n/N). The coordinate at phase two is N-3,
whose digits are complements of those of 3/N. Consequently

    u_(2n+2)=-1+4n-8ell(B_n).                       (24)

Write a signed-root coordinate as (N+5epsilon)/2, epsilon in {-1,1}.
At an even visit t=2n+2,

    Q=(6*4^n+5epsilon)/N is odd,
    B_n=(Q-1)/2,
    s_t^0=4n-8ell((Q-1)/2)-epsilon.                (25)

At an odd visit t=2n+3,

    Q=(12*4^n-5epsilon)/N=2+epsilon modulo four,
    B_n=(Q-2-epsilon)/4,
    s_t^0=-4n+8ell((Q-2-epsilon)/4)+3epsilon.       (26)

For (26), the remainder of 3*4^n after division by N is
((2+epsilon)N+5epsilon)/4, strictly between zero and N. The preceding
high reference carry is (1-epsilon)/2; substituting it in the one-step
memory recurrence supplies the last term 3epsilon. These details fix
the quotient and sign conventions.

There is also a formal antipodal identity. Let h=P/2, which is odd,
and let A be the signed parity sum of the first h base-four digits of
the phase-two coordinate. After h base-four steps each digit a becomes
3-a, so A is odd and

    s_t^0+s_(t+P)^0=(-1)^t*4A.                      (27)

The full formal memory has period L and no monotone full-cycle drift.
This is a reference identity; it does not extend inner-row deletion
across critical sites. For an actual history, (25) or (26) must be
combined with the centered correction (14). The exact population count
cannot generally be replaced by a constant or only a congruence.

### 6.1 A stronger centered criterion at even visits

Orient by the root sign, writing sbar=epsilon*s and
sbar0=epsilon*s_t^0. Formula (25) and the correction (14) give
sbar=3 modulo four. Filtering the five values in (18) by this class,
using sbar=2rhobar-2-hbar*m and odd hbar, gives exactly the necessary
residues

    sbar modulo 4m in T={m-4,m,3m-6,3m-2}.

Their least absolute representative is m-4, improving Theorem 2 for
actual seed histories. More precisely let kappa=floor((t-2)/3), and
for each v in T take a_v=((v-sbar0)/4) modulo m in [0,m-1]. The
division is integral because both v and sbar0 are three modulo four.
Any survivor must have an integer eta=epsilon*Z_t in [-kappa,kappa]
congruent to one of these a_v. Therefore the sufficient exclusion is

    min_(v in T) min(a_v,m-a_v)>kappa.

This uses the exact reference center, while still allowing every
exceptional history permitted by the potential bound. Its failure
does not prove existence of a raw path. The simpler sufficient bound
|s_t^0|+4*kappa<m-4 already proves extinction for all fourteen even
visits among the nineteen archived arithmetic controls, adding bases
2295,2703,5463 to the eleven covered by the uncentered visit bound.
These are individual arithmetic applications, not a census or a
uniform all-even-visit theorem. The five odd visits are inapplicable.
The [centered-criterion note](odd-pulse-centered-root-criterion.md)
gives the full residue table and an exact read-only reproduction.

## 7. Odd-phase visits admit long local survivors

The even-phase barrier is not a parity-free local theorem. At +R with
odd phase, the two smaller constants are 2m+1 before the root and m-2
at the root. A concrete construction shows a stronger obstruction to
short local proofs.

At forward offset j>=1 put x_j=5*2^(j-1). Before x_j leaves its ordinary
range, the reference is B with r=2m+2-x_j at odd offsets and C with
r=x_j-2 at even offsets. The smaller constants are x_j-1 and m+1-x_j,
respectively. Starting at rho_0=(m+1)/2 with s_0=-1,h_0=1, choose

    rho_j=(m-1)/2-x_j+j+2,  j odd,
    rho_j=(m+1)/2+x_j-j-2,  j even>=2.              (28)

Output bits zero at even offsets and one at odd offsets satisfy the
exact scalar sum law. The memories are s_j=(-1)^(j+1)(2j-1), with
height -3 at odd offsets and 1 at even offsets. If
m>=20*2^T+64T+256, the selected path through offset T is strictly
interior and has a complete raw lift. This permits forward length
of order log m.

A backward construction includes the preceding columns. For radius W>=2
assume m=3 modulo 2^W. At backward depth j=6q+r use

| r | z_r | First carries | h_r | s_r | Selected output bit |
| ---: | ---: | --- | ---: | ---: | ---: |
| 0 | 13 | (0,0) | 1 | -1 | 1 |
| 1 | 4 | (1,0) | 1 | 3 | 0 |
| 2 | 19 | (0,1) | -1 | -5 | 0 |
| 3 | 1 | (1,0) | 3 | 7 | 0 |
| 4 | 10 | (1,1) | -1 | -7 | 1 |
| 5 | 16 | (0,1) | -1 | 5 | 1 |

The depth-zero backward output is unused. Define

    a_j=(z_r*2^(j+1)-5(-1)^j)/21,
    w_(-j)=(a_j*N+5(-1)^j)/2^(j+1),
    s_(-j)=s_r-4q(-1)^r,
    rho_(-j)=r_(-j)+(s_(-j)+h_r*m)/2.              (29)

The z_r form the inverse -2 orbit of 5/2 modulo 21. Thus a_j is an
integer, and N=21 modulo 2^(W+2) makes every w_(-j) integral for j<=W.
The six rows obey both updates in (10) with z=0. The coefficient of m
in rho_(-j), including its exponentially decreasing term, lies between
1/2 and 7/4; after separating the term s_(-j)/2, the remaining constant
has absolute value below three, and |s_(-j)|<=2j+1. Therefore
m>=64W+256 gives strict interior margins.
Joining (29) to (28) gives a radius-W local raw path under

    m=3 modulo 2^W, m>=20*2^W+64W+256.              (30)

All carry ranges, six recurrences, and interior lifts are proved in the
[root-window note](odd-pulse-root-window.md), including complementation.

These windows can occur on actual qualifying reference cycles. Set
p=6661, a prime, and N=p^k. The small complete certificate is

    ord_p(-2)=2220=2^2*3*5*37,
    (-2)^2220=1+1751p modulo p^2,
    (-2)^1560=3/5 modulo p,
    5^2220=5312 !=1 modulo p.                       (31)

The proper-prime-quotient powers for the order are 6660,5312,2144,3468.
Principal-unit lifting proves order 2220p^(k-1), positivity, and critical
membership. The exponent of 3/5 stays even, so the signed-root visits
are odd. Since p=1+4*1665, its powers exhaust all units congruent to one
modulo four at dyadic moduli. For each W one may choose an exponent class
with p^k=21 modulo 2^(W+2), and then take arbitrarily large k in that
class. This enforces (30) and valuation two.

Taking N>10*2^(2W+3)+3 places the mandatory visit more than 2W+3 phases
from either critical endpoint: a smaller distance would force N to divide
a nonzero integer no larger than that bound. The selected radius-W window
then lies inside the usable half-arc, and its memories satisfy the absolute
linear bounds and common modulo-four class required at their absolute
relative phases.

This proves failure of a universal fixed-size barrier based only on local
raw legality, those absolute bounds, and the residue class. It does not
show that the witnesses satisfy the stronger centered band (14) for their
actual critical histories. It does not compute the actual seed memory
at the visit, place the witness's initial row in the seed frontier, or
prove seed-to-window reachability. Nor is a two-sided logarithmic length
claimed uniformly along the qualifying family; its proven statement is
arbitrarily long finite windows. These restrictions leave the uniform
odd-base pulse problem open.

## 8. Recovering exact scalar lifting after boundary contacts

There is a useful positive lifting statement between the first-hit theorem
and unrestricted raw propagation. For any legal source (a,d,e,f,p), suppose
t=y-rho lies in [1,2m-1]. Set

    A=d, D=(t-a) modulo two, E=f,
    x=(t-a-D)/2+b*d+m*f,
    u=(t+a-D)/2+m*f, v=(t-a+D)/2+m*f,
    low=t+e-f, p'=t-f+F.                            (32)

Both choices of F are legal. The unshifted halves lie in [0,m], and all
remaining digit bounds follow from interiority of t. No interior source
assumption is required. Thus one interior target frees the high second
carry; a second consecutive interior target makes both E and F free at
one common first-carry pair. It restores a complete four-row fiber.

It follows that a specified scalar path starting with a full interior
fiber has a raw lift if there are at least two interior states between
successive contacts with {-1,0,2m,b}. After each contact, (32) supplies
interior continuation, and the second interior target restores exactly
the freedom needed for the next midpoint boundary construction.

One interior state is insufficient in general. The legal output word
(b+1,0,b+1) has formal scalar path

    1 -> -1 -> 1 -> -1.

The first exceptional target forces e=0,f=1. The next interior target
has e=1, whereas the final exceptional target requires source e=0.
The raw third column is therefore impossible, although the first two
columns are legal. This output word is not asserted to occur on a
qualifying reference. It disproves the blanket scalar continuation
shortcut, not the desired uniform theorem. The complete proof and raw
controls are in the [fiber-recovery note](odd-pulse-fiber-recovery.md).

## 9. A threshold-family exclusion without large-factor primality

A previous local family

    b_n=3*2^(2n-1)-8n+7,
    N_n=3*4^n-16n+21, n>=3,

has explicit exceptional endpoints. Its qualifying root membership remains
an arithmetic question. A historical bounded scout left n=77 unresolved
because a large-factor primality-witness search hit its cap. That historical
record remains unchanged, but a smaller certificate settles its q2 status:

    N_77=1619*42314940858484295423593407370954766242354439,
    (-2)^809=1 modulo 1619.

Since 809 is odd and 1619>2, -1 cannot be a power of -2 modulo N_77:
raising such an equality to 809 would give 1=-1 modulo 1619. No primality
or exact-order assumption is needed. With unit critical coordinates this
excludes the opposite critical pair. If either root or critical coordinate
is nonunit, the preserved gcd already prevents their orbit membership:
gcd(N,5) and gcd(N,3) can agree only when both are one.

The same divisor excludes an explicit infinite set. Put D=1619, e=809,
M=De=1309771. The expression N_n is periodic modulo D with period M.
For each r in {0,...,808}, define

    a_r=(3*4^r+21)*16^(-1) modulo D,
    n_r=r+e*((a_r-r)*e^(-1) modulo D).              (33)

CRT gives precisely the exponents n=n_r modulo M for which D divides
N_n. The classes are distinct, so there are exactly 809 of them, with
density 1/1619 among exponent classes. The class 77 modulo M is one.
No minimal-period or qualifying-base-density assertion is needed.

Separately, 3 divides N_n exactly when n=0 modulo three, and 5 divides
N_n exactly when n=3 or 4 modulo ten. Their union excludes 14 classes
modulo thirty by the gcd invariant. These arithmetic exclusions do not
prove that all threshold members fail the target hypotheses. The
[odd-order obstruction note](odd-threshold-odd-order-obstruction.md)
provides the elementary certificate and provenance details.

## 10. Controls, review, and remaining work

The main theorem rests on the potential inequality, the two-column lower
bound, the all-exponent arithmetic family, and the exact margin (21).
Finite controls validate implementations and preserve failed approaches;
they are not premises for extrapolating uniform extinction.

| Evidence | Scope and interpretation |
| --- | --- |
| Signed-root controls | 44 distinct archived bases; all actual saved tails had already died before their visits. Large-family locations use modular arithmetic, not complete root words. |
| Formal root-memory controls | 19 small full reference cocycles check quotient formulas, signs, both parities, and antipodal reflection. Formal continuation after tail extinction is not an actual surviving path. |
| Potential review | All 16 edge inequalities checked exactly; an independent bounded raw audit checks 27,104 allowed edges, including ordinary boundary sources. The telescoping argument proves the unbounded result. |
| Root-window tests | Seven focused tests check raw two-column restrictions, selected local paths and complements, the 6661 certificate, and dyadic exponent classes. |
| Fiber recovery | 18,048 one-column controls, 24,832 two-column controls, and 20 false-continuation controls; the all-base proof is (32). |
| Threshold divisor | Integer factor identity, odd annihilating power, all 809 CRT residues, and the thirty-class gcd pattern; no factoring or large-factor primality oracle is required. |

A base-887 restart at its root visit with substituted memory -71 survives
to J, despite satisfying a magnitude bound and congruence. It omits the
preceding column and therefore is not a counterexample to Theorem 2 or 3.
Likewise, five selected odd-visit controls with unrestricted incoming raw
rows eventually empty in 18 through 33 local columns; that finite sample
does not imply a universal window. The odd local construction in Section 7
specifies why such an inference would need additional global information.

The [independent cocycle and recovery review](odd-pulse-cocycle-and-recovery-review.md)
checks the potential on raw endpoint histories, the arithmetic formulas,
the recovery statement, the divisor argument, and the reset composition.
The source notes distinguish producer-only archives from independently
replayed raw controls. Frozen papers and earlier checkpoints are preserved.
The certificate files are arithmetic and source-binding records, not
proof-assistant formalizations.

The remaining mathematical tasks are specific. For even visits, Section
6.1 gives a stronger centered criterion; proving that every qualifying
even visit satisfies it, or a suitable alternative, remains open.
For odd visits, the exact digit count
(26), centered correction band (14), and reachable occupancy must be
combined; local legality alone is insufficient. Boundary contacts still
require raw carries or a proved recovery condition. Beyond fixed-prefix
avoidance, all-width auxiliary conclusions require the appropriate spatial
and finite-center arguments. Finally, any ordinary Lychrel construction
requires a separate bridge back to canonical reverse-and-add and an
infinite continuation proof.

The [unfinished arithmetic routes](odd-pulse-unfinished-arithmetic-routes.md)
preserve the character-sum proposal, incomplete boundary classification,
and modulo-eight cautions as future work, with no additional extinction
claim.

The infinite 1781-family theorem closes a genuine unbounded case of the
odd-base pulse problem while retaining these distinctions.
