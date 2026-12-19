# Character sums, sparse exceptional carries, and global pulse extinction

## Abstract

We study a remaining carry pulse in the necessary inverse-prefix relation
for retained-width auxiliary reverse-and-add in odd bases. The formal
carry memory is an incomplete multiplicative-orbit parity sum. A
finite-group character expansion gives an explicit bound of order
`N^(3/4) log^2 N`, including composite moduli and imprimitive characters.
Every qualifying even-root instance with `N>=2^96` consequently has
uniform first-pulse extinction, allowing every earlier exceptional carry
history. Two further arithmetic constructions cover independent-exponent
families without a large-modulus restriction.

A second argument counts the reference coordinates at which short gaps
between exceptional carries are possible. Their number is uniformly
`O(n/log n)` over a nonrepeating reference interval of n columns, and is
`O(n^(2/3) log(n+2)^(1/3))` in the 6661 prime-power family. Together with
an interval version of the character estimate, this yields extinction
for either root parity when `N>=2^128` and `L>=N/16`. In particular it
covers all `N=6661^k` with `k>=13` and `k=1 modulo four`, an infinite
odd-root family.

The global argument is necessary: the same family has arbitrarily long
local raw windows agreeing exactly with the deterministic formal memory,
with zero exceptional correction at every phase. For sufficiently large
members the global theorem excludes seed survival through the required
endpoint. Reachability of an earlier local window remains a separate
question: a path could reach it and die later. The remaining problem concerns smaller moduli and qualifying
orbits too short for the present interval-distribution estimate. None of
these results establishes an ordinary reverse-and-add Lychrel seed.

This paper continues the [root-window paper](odd-pulse-root-window-research-continuation.md).
Earlier documents are retained as historical checkpoints. Detailed raw
carry classifications, derivations, and source-bound controls are linked
at the relevant steps; no claim of mathematical novelty is made.

## 1. Objects and the exact scope of extinction

For a base b, ordinary reverse-and-add is `T_b(n)=n+reverse_b(n)`, with
canonical integer representations. A Lychrel seed never reaches a
palindrome under this map; a palindromic starting seed counts at time zero.
Finite survival does not prove this property.

The present auxiliary map instead acts on retained words `(c,n)` with
`0<=c<b^n`, including leading zeros. Writing R_n for width-n reversal,

    v=c+R_n(c),
    Q_b(c,n)=(v+R_n(v)+1,n+1), provided v<b^n.

It has two additions, an extra one, and a domain condition. A theorem
about Q_b or a necessary prefix relation for Q_b requires an additional
argument before it can imply anything about infinite T_b survival.

A radial symbol is the sum of two digits equidistant from the outside.
A raw carry row is `(a,d,e,f,p)`, with four Boolean carries and
`0<=p<b`. When it reads radial output y and emits radial input x, its
next row `(A,D,E,F,p')` satisfies

    u=x+a-b*A,             v=x+D-b*d,
    low=u+v+e-b*E,         p'=u+v+F-b*f,
    y=p+low.

All four intermediate digits lie in `[0,b-1]` and `0<=x<=2b-2`.
The exterior roots are `(0,0,1,0,0)` and `(0,0,1,1,1)`.
A complete length-L path from a root defines the necessary relation
`U in Pre(V)` by reading V and emitting U, with unrestricted terminal
carries. An actual sufficiently wide auxiliary predecessor gives such a
path. A necessary path need not have a realizable finite center.

A stationary radial word S is read and emitted by a root-return path
with x=y in every column. Let i1<i2 be its absolute critical indices.
The classified intermediate word P_(0,1) selects no interval at the
first critical site and a length-one interval at the second. A fourth
avoiding chain means a complete necessary chain

    W4 -> W3 -> W2 -> P -> S, P!=S,

where each arrow has the inverse-prefix meaning defined above. These
are finite-prefix objects; stationary or intermediate radial words do
not themselves specify a finite retained center.

Set `b=2m+1`, `N=4m+9=2b+7`, and `g=-2`. Throughout, a *qualifying*
reference is stationary-positive, has exactly two critical sites, and
satisfies `v2(b+5)=2`. In this class `m>=27`, `m=3 modulo four`,
`gcd(N,15)=1`, and the stationary coordinates obey `w'=g*w modulo N`.
The root is `5/2`, the critical coordinates are `-3/4` and `3/4`, and
fractions denote inverses modulo the odd integer N. Positivity is the
absence of 5 from the signed powers of two modulo N. The stationary
classification includes raw legality, not only modular membership.

Let `L=ord_N(g)`, `P=L/2`, and `J=P-2`. The qualifying arithmetic gives
`g^P=-1` and `P=2 modulo four`. Complementing if necessary, place the
first critical coordinate `-3/4` at relative phase zero. The remaining
first-site length-one pulse has a sound incoming seed at phase two:

    (1,0,e,f,(m-1)/2-e+f), e,f in {0,1}.

The [pulse reduction](odd-pulse-memory.md) removes the inner row exactly
through the required interior half-arc. The outer row then reads one of
`C_t,C_t+m`. Emptying the whole incoming superset is sufficient; equality
with the actual root-reachable seed is unnecessary.

The [reset composition](odd-two-critical-reset.md) shows that extinction
by J-1 forces the third normalized reset at absolute phase i2-2. The
remaining local exclusion then gives `Pre^3(P_(0,1))=empty` and excludes
fourth avoiding chains in this same necessary L-pair relation. This is
the meaning of those conclusions below. An unrestricted all-width entry
bound, arbitrary Q_b termination, and ordinary Lychrel existence are
separate problems.

## 2. Memory identities retained through every boundary

Write the stationary reference as `(c,d,r)`, with next high carry D.
Its coordinates decode by classes A, B, C, D as

| Class | (c,d) | r |
| --- | --- | --- |
| A | (0,0) | w-2m-6 |
| B | (0,1) | w-2m-7 |
| C | (1,0) | w-2 |
| D | (1,1) | w-3 |

Normalize the outer row by `rho=p+e-f` and put `z=E-f` for a raw edge.
The exact law is

    rho+rho'=y+(b+1)z, y=C+beta*m, beta in {0,1}.

The exceptional normalized endpoints are -1 and b. A nonzero z enters
one of them; every ordinary target in `[0,2m]` has z=0. Ordinary boundary
contacts at 0 and 2m remain legal and are retained throughout.

There are pathwise odd integer annotations s,h with

    2rho=2r+s+h*m, s_2=1, h_2=-3,
    s'=-s+2*epsilon+4z,
    h'=2K+2beta-h+4z,

where `(K,epsilon)=(1-3d,1-2d)` at even phases and
`(d-1,c+D-1)` at odd phases. Define s_t^0 by setting every z to zero,
starting at the same seed. The [cocycle theorem](odd-pulse-critical-root-cocycle.md)
then gives

    s_t=s_t^0+4Z_t,
    Z_t=sum_(j=2)^(t-1) (-1)^(t-1-j)z_j,
    |s_t^0|<=2t-3, |Z_t|<=floor((t-2)/3).

These annotate actual raw paths. They do not assert that arbitrary
choices of beta,z lift to a path. In particular knowing the formal
center does not determine the reachable carry fibers.

There is a compulsory signed-root visit `7<=t<=P-4`. For even t the
[centered two-column obstruction](odd-pulse-centered-root-criterion.md)
requires every survivor of its preceding and root columns to satisfy
`|s_t|>=m-4`. Odd t has a different local alphabet and no such barrier.

## 3. Arithmetic families and the universal order bound

Using only `|s_t|<=F(t)=2t-3+4 floor((t-2)/3)`, an even-root instance
is extinct whenever `F(P-4)<m-4`. Keeping the integer rounding gives

    N>4L+16*floor(L/6)-51.

Thus `L/N<=3/20` is sufficient. This yields the two new unbounded
families, with numerical base always `(N-7)/2`:

    N=13^a*29^c*137^d,
    a,c>=0, a+c>=1, d>=1, a+c+2d=3 modulo four;

    N=12037^k, k>=1, k=1 modulo four.

The [arithmetic proof](odd-even-root-arithmetic-extension.md) certifies
orders and logarithms of 3/5 at the four primes. Nonzero lifting
coefficients give the orders at every prime power. In the product
family the local orders have pairwise gcd four and compatible logarithms,
so generalized CRT works for independently varying exponents. The
factor 137 certifies positivity. In the second family
`5^708=1582 modulo 12037`, excluding signed powers of two; the logarithm
415 is odd, which is the parity property needed for an even relative
root visit. It need not be one modulo four.

A useful restriction holds for every qualifying modulus:

    L<N/3; with at least two distinct primes, L<N/4.

Indeed each prime-power local order has 2-adic valuation two, since
`g^P=-1` and `P=2 modulo four`. For a single prime power, `N=5 modulo
16` makes the unit group order have valuation two as well. The subgroup
of signed powers of two is proper by positivity, so its odd index is
at least three. With r>=2 distinct primes, CRT bounds the lcm of local
orders by their product divided by `4^(r-1)`, hence by
`phi(N)/4^(r-1)<N/4`. No prime-power lifting assumption is needed here.

Every prime divisor is one modulo four, and 3 and 5 are absent. The
smallest possible prime is 13; every other distinct prime is at least
17. Consequently `2^omega(N)<=2N^(1/4)`. This loose but explicit bound
is useful for imprimitive characters.

## 4. A character estimate for the formal memory

The [complete derivation](odd-pulse-character-bound.md) proves

    |s_t^0|<=16N^(3/4)(1+ln N)(2+ln N)+3             (1)

throughout the usable half-arc. Here and below logarithms are natural.
The main ingredients, including the normalization relevant to composite
moduli, are as follows.

For a primitive nonprincipal character psi of odd conductor q, its
additive Fourier coefficients vanish at nonunit frequencies. Otherwise
primitivity would fail on the kernel of unit reduction to a proper
divisor modulus. At unit frequencies the coefficients all have the same
magnitude, and Parseval makes that magnitude sqrt(q). Fourier inversion
and the reciprocal-sine harmonic bound give

    |sum_(a=1)^M psi(a)|<=sqrt(q)(1+ln q).

This applies to arbitrary M after removing complete periods. If chi
modulo N is induced from psi, inclusion-exclusion over primes of N
absent from q expresses its partial sums as at most `2^omega(N)` such
primitive sums. Primes already dividing q need no extra exclusion.

For canonical residues define `f_N(x)=2*(x modulo two)-1`. Its complete
sum against an even character is zero by `x -> N-x`. For odd chi,

    sum_(x mod N) f_N(x)chi(x)
      =-2chi(2)*sum_(a=1)^((N-1)/2) chi(a).

Thus every complete parity-character sum has magnitude at most
`2*2^omega(N)*sqrt(N)*(1+ln N)`.

Let `K=<4>` in the unit group, of order P. A character of K extends
to the full group. If K has index d, its indicator is the sum of the d
annihilator characters divided by d. Therefore twisted coset sums on K
are averages of full-group character sums with unit phase factors.
There is no extra subgroup-index loss, and the full unit group need
not be cyclic.

A time-interval indicator on `Z/PZ`, with normalized discrete Fourier
coefficients, has Fourier l1 norm at most `2+ln P`. Expanding it bounds
every incomplete coset parity sum by the preceding complete-sum bound
times this norm. Finally, if x_j is the canonical representative of
`3*4^j modulo N`, then

    x_(j+1)=4x_j-a_j*N, a_j=floor(4x_j/N),
    a_j modulo two = x_(j+1) modulo two.

The exact memory cocycle is four times the corresponding digit-parity
sum plus a constant of magnitude at most three. Using
`2^omega(N)<=2N^(1/4)` and `P<=N` proves (1). No distribution assumption
about the base-four digits has been made.

For an explicit cutoff put
`B(x)=x^(-1/4)(1+ln x)(2+ln x)`. Its logarithmic derivative is
`-1/4+1/(1+ln x)+1/(2+ln x)`, negative when `ln x>=8`. At `x=2^96`,

    16B(x)<16*97*98/2^24<1/72,
    72*16*97*98=10950912<16777216.

This proves `|s_t^0|<N/72+3` for every `N>=2^96`.

## 5. All sufficiently large even-root instances

**Theorem 1.** Every qualifying even-root instance with `N>=2^96` has
pulse extinction by J-1, the third normalized reset, and exclusion of
fourth avoiding chains in the relation defined in Section 1.

At its compulsory root phase `t<=P-4`, the universal order bound gives

    4|Z_t|<=4(P-6)/3=2L/3-8<2N/9-8.

By Section 4, every actual history therefore satisfies

    |s_t|<17N/72-5.

The even-root survival threshold is `m-4=(N-25)/4`. Its excess over this
upper bound is `N/72-5/4>0`. This contradiction empties the whole seed
superset by `t+1<=P-3=J-1`; the imported reset composition applies.

The cutoff is conservative. The finite set below it is not claimed
exhaustively checked. The arithmetic families in Section 3 cover many
smaller members but do not close that entire gap.

## 6. Arithmetic sparsity of exceptional histories

The [boundary classification](odd-pulse-boundary-contact-constraints.md)
solves the complete raw boundary-to-boundary equations. The smaller
output must be one of `0,m-1,2m+1,3m`. The corresponding reference
coordinates are `+/-5/4` or `+/-7/4`, with specified phase parity.
Antipodes are P columns apart, so there are at most two candidate
columns in a critical half-arc. This does not prove two interior states
between every pair of boundary contacts.

For the stronger counting argument put `q_t=4rho_t+9 modulo N`.
The normalized raw law becomes

    q_(t+1)=-q_t-4w_t+delta_t-10z_t modulo N,

with `|delta_t|<=14` at even phases and at most 13 at odd phases.
Exceptional q values are +/-5. If consecutive exceptional visits are k
columns apart, ordinary boundary contacts inside the gap are allowed.
Summing the recurrence and using `w_(a+j)=(-2)^j w_a` yields

    4(2^k-1)w_a=A modulo N, |A|<=14k+10.

Consecutive exceptional visits cannot have k=1. For each fixed k there
are at most `28k+21` right-hand sides and at most `gcd(2^k-1,N)`
solutions for each. Distinct reference coordinates give distinct phases.
On n nonrepeating columns, an ordinary initial row therefore has at most

    E<=1+M_K(N)+floor(n/(K+1)),
    M_K(N)=sum_(k=2)^K (28k+21)*gcd(2^k-1,N)          (2)

exceptional targets, for every integer K>=1. The last term bounds long
gaps; the sum bounds short ones. Since `|Z|<=E`, this also bounds every
actual signed correction, regardless of cancellations.

The elementary estimate
`M_K<=(28K+21)2^(K+1)` and `K=floor(log_2(n)/2)` show
`E=O(n/log n)` uniformly in the base. For `N=6661^h`, the exact order
`ord_6661(2)=2220` and nonzero lift coefficient give

    gcd(2^k-1,6661^h)=1 if 2220 does not divide k,
    gcd(2^k-1,6661^h)=6661^min(h,1+v_6661(k/2220)) otherwise.

Writing `p=6661`, `d_j=2220p^(j-1)`, `u_j=floor(K/d_j)`, the exact sum is

    M_K=14K^2+35K-49
      +sum_(j=1)^h (p^j-p^(j-1))*(14d_j*u_j*(u_j+1)+21u_j).

It is `O(K^2(1+log K))` uniformly in h. Choosing K on the scale
`(n/log(n+2))^(1/3)` gives the sharper bound in the abstract. The exact
sum, rather than its asymptotic notation, supports finite arithmetic
applications.

## 7. Extinction on sufficiently long orbits, including odd roots

**Theorem 2.** Every qualifying instance with `N>=2^128` and `L>=N/16`
has extinction by J-1, for either parity of the compulsory signed root.
It has the same reset and avoiding-chain consequences as Theorem 1.

The [long-orbit proof](odd-pulse-long-orbit-extinction.md) supplies the
full interval character calculation and exact constants. The argument
has two separate steps.

First all actual memories throughout the half-arc are small. At this
larger cutoff, (1) gives `|s_t^0|<N/1024+3`. Take K=64 in (2). Since
`n=t-2<N/6`,

    |s_t|<N/1024+7+7252*2^65+2N/195<(N-9)/64=m/16.

The final comparison holds already at `N=2^128` and improves thereafter.
This keeps all earlier exceptional and ordinary boundary histories.

Second force a visit to a robust extinction interval. At an even phase
in class A, the [three-column criterion](odd-pulse-lifted-memory.md)
needs

    21m/32<=r<=43m/64, |s_t|<=m/16.

It then kills every raw history within three columns. In w coordinates
this is an integer interval I of at least `(N-265)/256` residues.
Inclusion-exclusion and `phi(N)>=sqrt(N)` show that its fraction among
units is at least 1/512 at the present cutoff.

For every nonprincipal character modulo N, an interval character sum
has magnitude at most `2*2^omega(N)*sqrt(N)*(1+ln N)`. This follows by
taking a difference of the primitive/imprimitive partial sums in Section
4; primitive even nonprincipal characters obey the same Gauss argument.
Subgroup averaging now retains the principal character as the main term.
For n consecutive even-phase reference coordinates, the number lying in
I differs from `n*|I intersect units|/phi(N)` by at most

    D_N=4N^(3/4)(1+ln N)(2+ln N).

Use the even phases `2,4,...,P-6`, so `n=L/4-3`. At `L>=N/16`,

    n/512-D_N
      >=N*(1/32768-4*129*130/2^32)-3/512>0.

The coefficient is exactly `63992/2^32>0`. Thus at least one usable
reference column lies in I. Extinction occurs no later than P-3=J-1.
This uses the full trajectory, rather than a fixed window at its root.

More generally, with `N>=2^128`, the sufficient length condition is

    L>8192N^(3/4)(1+ln N)(2+ln N)+12.

For the qualifying odd-root family `N=6661^k`, `L/N=2220/6661>1/16`.
The valuation-two exponents are `k=1 modulo four`. Every such k>=13
satisfies `N>=2^128`, proving an unbounded odd-root extinction result.
No new verification of the smaller exponents 5 and 9 is implied.

## 8. Exact local memory still does not imply reachability

For every radius W>=2 there are infinitely many qualifying members of
`N=6661^k` with a complete raw window of that radius around the odd
signed root such that

    s_(t+j)=s_(t+j)^0, Z_(t+j)=0, -W<=j<=W.           (3)

These satisfy the formal-memory residue and every upper bound on the
number or magnitude of exceptional corrections. They need not be
reachable from the critical seed. In sufficiently large members,
Theorem 2 excludes a seed path continuing through J, but does not by
itself show that an earlier local window is unreachable.

The construction begins with the frozen positive-root local path of
root memory -1. Orient the actual signed root by epsilon in {-1,1},
write `S_0^0=epsilon*s_t^0`, and set `Delta=S_0^0+1`. The odd-root
cocycle gives `Delta=0 modulo four`. Translate local memory by
`(-1)^j Delta` and normalized value by `(-1)^j Delta/2`. Neighboring
scalar translations cancel. The memory recurrence is unchanged, and
matching at the root forces equality throughout the window.

For sufficiently large k in the exponent class
`6661^k=21 modulo 2^(W+2)`, the frozen geometric construction exists
and the whole window lies inside the critical half-arc. Section 4 gives
`|Delta|/2<N/144+2`. Its available backward clearance is
`m/4-W-9/2`; the exact excess over that shift bound is

    (8N-144W-1017)/144.

Taking k large makes this nonnegative. The forward values also remain
strictly interior. The interior-fiber lemma therefore supplies a full
raw lift, proving (3). All exponent and size conditions are compatible
with infinitely many k, including those covered by Theorem 2.

The [centered-compatibility proof](odd-root-centered-compatibility.md)
records an earlier, independent construction that clips the translation
inside the linear correction band without using any character bound.
It retains that intermediate argument and its limitation. The
[analytic note](odd-pulse-character-bound.md), Section 9, proves the
stronger exact equality above.

A small illustration is already available at base 3327: the root phase
is 661 and its exact formal memory is -1. A radius-two raw window has
normalized values `[1662,2495,832,829,838]` and memories
`[-5,3,-1,1,-3]`, agreeing exactly with the formal center. The archived
actual pulse is empty at phase 13. This finite example illustrates the
reachability distinction; it is not the proof of the unbounded claim.

## 9. Failed shortcuts and remaining work

Several tempting inferences are explicitly excluded by the proofs.
Complete orbit cancellation does not control a prefix; the time Fourier
norm is needed. Primitive character estimates cannot be applied to an
arbitrary composite modulus without conductor reduction. Subgroup
extension uses a normalized average; omitting its divisor would destroy
the useful exponent. Exceptional switches cannot be erased when bounding
actual memory. Their signed potential and reference-dependent counting
are separate necessary constraints.

At odd roots, neither a centered correction interval nor exact formal
agreement can replace seed reachability. The local windows in Section 8
survive every such local test. Conversely, their local legality is not
a counterexample to extinction; Theorem 2 excludes survival through the
required endpoint even when earlier local windows are legal.
The earlier scaling-limit surviving cycle also does not establish an
actual qualifying trajectory, because its omitted constants and root
itinerary matter.

For even roots, all `N>=2^96` are covered within the qualifying class.
For either root parity, Theorem 2 covers sufficiently long orbits and
all sufficiently large members of any qualifying family whose L/N stays
bounded below. Smaller moduli and sufficiently short odd-root orbits
remain. A useful next step is to replace the general interval-distribution
bound with stronger arithmetic information for these short orbits, or
to constrain the complete occupancy history from the critical seed.
There is no assertion here of termination for every odd-base auxiliary
trajectory or of an ordinary Lychrel seed.

## 10. Proof review and reproducible evidence

The written inequalities and finite-group arguments prove the unbounded
statements. Source-bound validators check exact constants, arithmetic
certificates, selected raw windows, and bounded Fourier identities.
Floating-point Fourier controls test formulas only; they do not certify
infinite inequalities by rounding. Their separate roles are recorded in
the reports and [integration audit](odd-pulse-character-integration-audit.md).

The new [checkpoint verifier](../scripts/check_character_pulse_checkpoint.py)
preserves every non-overview binding in the root-window checkpoint,
checks the current source/report and review bindings, validates the new
English text and links, and records the complete new inventory. The
inherited 1,254 tests and deltas 28, 21, 14, and 7 are retained without
rerunning unchanged suites. No full large reference word or old broad
search is needed for the present proofs.
