# Linking the critical pulse cocycle to its compulsory root visit

**English** · [简体中文](odd-pulse-critical-root-cocycle.zh-CN.md) · [Topic index](topics.md)

## Scope and result

Assume the stationary-positive, two-critical, valuation-two setting of
the frozen pulse reduction: b=2m+1>=51, m=3 modulo four, N=4m+9,
g=-2, and L=ord_N(g)=4 modulo eight. Put P=L/2. Complement the
reference so its first critical site is A at relative phase zero.
Then its coordinate is w_t=-3*g^(t-2) modulo N, with w_2=N-3.

This note gives exact identities linking the reference digit cocycle
to the compulsory visit to one of the two signed root coordinates
epsilon*5/2, epsilon in {-1,1}. It proves:

* Exactly one signed root occurs in the critical half-arc, at a phase
  j satisfying 7<=j<=P-4. It therefore lies strictly before J=P-2.
* The parity of j identifies whether 3<4> contains 5 or 10.
* The formal switch-free memory at that visit is an explicit parity
  digit count of an integer quotient of 6*4^n+5*epsilon or
  12*4^n-5*epsilon by N.
* The entire formal memory satisfies an exact antipodal reflection
  identity, not monotone growth.
* Exceptional switches cannot occur in consecutive columns. Keeping
  their signed correction improves the uniform memory and frontier
  bounds even when exceptions have already occurred.

The formulas identify the memory of an actual tail at the root visit
only if no exceptional second-carry switch has occurred before it.
Ordinary outer boundaries are allowed for this necessary identity.
After exceptional switches the formal memory remains a reference
quantity, and the pathwise corrections from the frozen lifted-memory
theorem must be added. No existence equivalence is asserted. The
correction bound below allows earlier ordinary and exceptional boundary
contacts.

A raw counter-control below shows why replacing the exact digit count
by its magnitude bound and congruence cannot finish the proof. Uniform
tail extinction and the third normalized reset remain open.

## The unique signed root inside the critical half-arc

Both 3 and 5 are units modulo N. Indeed the root coordinate 5/2 and
critical coordinate -3/4 lie on the same multiplicative orbit, so they
have the same gcd with N. Those gcds divide 5 and 3, respectively, and
must both be one. The target hypothesis gives $3/5\in H=\langle g\rangle$ and $-1\in H$.
Thus both signed roots occur in the critical orbit. Multiplication by
g^P=-1 interchanges them, so their phases differ by P. Exactly one
occurs among 0,...,P-1; write its coordinate as

    w_j=(N+5*epsilon)/2,  epsilon in {-1,1}.          (1)

For j=0,...,6 the equality would imply N divides an integer of absolute
value at most 101. To see this without fractions, use w_0=-3/4,
w_1=3/2, and w_t=-3*g^(t-2) for t>=2. After clearing the powers of two,
the possible differences are -3-10*epsilon, 3-5*epsilon, and
-6*g^(t-2)-5*epsilon for t=2,...,6. Their absolute values are at most
13, 8, and 101, respectively, and none is zero. Since N>=109, these
phases are excluded.

At the opposite critical site w_P=3/4. Its three predecessors have
coordinates -3/8, 3/16, and -3/32. Equality to a signed root would
make N divide one of -3-20*epsilon, 3-40*epsilon, or -3-80*epsilon.
These are nonzero and have absolute value at most 83<N. Thus
j is not P-1, P-2, or P-3, proving

    7 <= j <= P-4 < J=P-2.                          (2)

This is an exact visit inside the relevant half-arc, not an assumed
equidistribution property of powers of four.

## An antipodal reflection identity for the formal memory

Use the switch-free recurrence from the frozen arithmetic cocycle,
starting at s_2=1. At even phases write u_t=s_t-2d_t. Put

    a_i=floor(4*w_(2+2i)/N),
    q_i=2*(a_i mod 2)-1,
    h=P/2,  A=sum_(i=0)^(h-1) q_i.                  (3)

Here h is odd, and a_(i+h)=3-a_i. Therefore q_(i+h)=-q_i, A is odd,
and u_(2+2n)=-1+4*sum_(i=0)^(n-1)q_i. For 0<=n<=h,

    u_(2+2n)+u_(2+2n+P)=4A-2.                       (4)

The reference high carry also complements after P phases. Consequently
the even memory sums to 4A. On odd phases the sum changes sign because
both epsilon terms in the one-column recurrence complement. Hence
the full formal identity is

    s_t+s_(t+P)=(-1)^t*4A.                          (5)

The formal memory repeats after L=2P phases. Since A is odd, the right
side of (5) is always four modulo eight. Neither the sign nor magnitude
of A is fixed. Equation (5) applies to the formal reference cocycle;
it does not extend the inner-row deletion across critical sites or
construct a raw path around a full cycle.

## Quotient formulas at the signed root

For a nonnegative integer X, let ell(X) count the base-four digits
of X that are odd. Leading zeros do not contribute. The first n
base-four digits of 3/N form the integer

    B_n=floor(3*4^n/N).                             (6)

This is exact integer division. Because the even critical reference
starts at (N-3)/N, its first n digits are the digitwise complements
3-a of those of 3/N. Their signed parity sum is consequently

    sum_(i=0)^(n-1) q_i=n-2*ell(B_n),
    u_(2n+2)=-1+4n-8*ell(B_n).                      (7)

At an even signed-root visit j=2n+2, (1) is equivalent to

    Q=(6*4^n+5*epsilon)/N being an odd integer,
    B_n=(Q-1)/2.                                   (8)

The reference high carry is d_j=(1-epsilon)/2. Substituting in (7)
therefore gives

    s_j=4n-8*ell((Q-1)/2)-epsilon.                  (9)

At an odd visit j=2n+3, the equivalent quotient is instead

    Q=(12*4^n-5*epsilon)/N,
    Q=2+epsilon modulo four,
    B_n=(Q-2-epsilon)/4.                            (10)

To verify the last equality, write 3*4^n=(Q*N+5*epsilon)/4 and use
N=1 modulo four. Its remainder modulo N is
((2+epsilon)*N+5*epsilon)/4, strictly between zero and N.
The preceding even high carry equals the root's low carry,
d_(j-1)=c_j=(1-epsilon)/2. The odd memory update now gives

    s_j=-4n+8*ell((Q-2-epsilon)/4)+3*epsilon.         (11)

In particular (9) and (11) imply the exact phase-dependent residues

    even j: s_j=4n-epsilon modulo eight,
    odd j:  s_j=-4n+3epsilon modulo eight.           (12)

Both imply s_j=-epsilon modulo four. These are deterministic formal
memory values, not freely chosen residues. The digit population count
in (9) or (11) is the substantive integer information beyond (12).

## Root-visit parity and the two small numerators

Let K=<4>, an index-two subgroup of H with -1 in K and 2 not in K.
At an even visit, multiplying -3*4^n=epsilon*5/2 by -4 gives
3*4^(n+1)=-epsilon*10. Hence 3K contains 10.
At an odd visit, 6*4^n=epsilon*5/2 gives
3*4^(n+1)=epsilon*5, so 3K contains 5. The alternatives are exclusive,
and thus

    j even iff 10 in 3K,
    j odd  iff 5 in 3K.                             (13)

This connects the actual phase and the appropriate quotient formula
to the root-arithmetic criterion, rather than treating the K orbit
as an arbitrary antipodal digit word.

## Nonconsecutive exceptions and a stronger pathwise correction bound

The inner-row formula has a useful exact omission. Its smaller output
C is always in [0,m-1] or [2m+1,3m], since

    C=(r'-a-D_inner)/2+b*d_inner,
    1<=r'<=2m-1.

The parity choice of D_inner makes the first half an integer in
[0,m-1]. Consequently neither allowed output C or C+m equals 2m.

Let z_t=E_t-f_outer,t for an actual raw outer column. A nonzero z_t
forces its target normalized value to be b when z_t=1 and -1 when
z_t=-1. Suppose the source value is already exceptional and the next
column also has a nonzero switch. The raw law

    y=rho+rho'-(b+1)z

then gives the following complete table:

| Source rho | Target rho' | z | Required y |
| ---: | ---: | ---: | ---: |
| b | b | 1 | 2m |
| -1 | -1 | -1 | 2m |
| -1 | b | 1 | -2 |
| b | -1 | -1 | 4m+2 |

The first two outputs are omitted by the inner alphabet; the other
two are outside [0,4m]. Thus a column following an exceptional target
always has z=0:

    z_t != 0 implies z_(t+1)=0.                     (14)

The first two columns, t=2 and t=3, have no exception either. The
frozen closed-prefix theorem already proves this for every m>=27;
explicitly the successive normalized outer values are (m+5)/2 at
phase three and {(m-15)/2,(3m-15)/2} at phase four, all interior.
It follows that the number of exceptional columns before phase t
is bounded by

    nu_2=0,
    nu_t=floor((t-3)/2),  t>=3.                     (15)

Let s_t^0 be the formal memory in the earlier sections, and s_t the
pathwise lift through exceptions. Iterating the exact switched update
from the frozen lifted-memory theorem gives

    s_t=s_t^0+4Z_t,
    Z_t=sum_(j=2)^(t-1) (-1)^(t-1-j)*z_j,
    |Z_t|<=nu_t.                                   (16)

There is a sharper bound on this *signed* correction. Retain the low
second carry e and classify rho as normal N, positive exceptional P
(rho=b), or negative exceptional M (rho=-1). The only necessary
transitions are

    N,e -> N,E with z=0, for either E,
    N,1 -> P,1 with z=1,
    N,0 -> M,0 with z=-1,
    P,1 -> N,0 with z=0,
    M,0 -> N,1 with z=0.

For the nonzero switches, raw digit legality forces source e=1 for
z=1 and e=0 for z=-1. At P the entire raw fiber has e=1,f=0; at M it
has e=0,f=1. The next switch is zero by (14), giving the two forced
successors in this table. Ordinary boundary restrictions can only
remove transitions from this necessary automaton.

Start at phase four, where the row is normal and Z=0. After n=t-4
more columns put A_n=(-1)^n Z_(n+4), and let p=n mod 2. An edge with
switch z changes A by Delta=(-1)^(p+1)z. The following eight-state
potential V proves a uniform bound:

| p | N,e=0 | N,e=1 | P,e=1 | M,e=0 |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 0 | 1 | 2 | -3 |
| 1 | 1 | 0 | -3 | 2 |

For every one of the 16 listed directed transitions,
3*Delta-1<=V(target)-V(source), verified by direct substitution.
Summing along a path gives 3A_n-n<=V(final)-V(initial)<=2, because
the initial potential is zero or one and every potential is at most
two. Complementing e and exchanging P with M reverses every z and
proves the same bound for -A_n. Since A_n is an integer,

    |Z_t| <= kappa_t=floor((t-2)/3),  t>=2.          (17)

For t=2,3,4 this states Z=0, already proved by the initial prefix.
The potential proves the remaining cases without extrapolating a
finite path enumeration. The automaton is a necessary relaxation;
its abstract paths are not all claimed to lift to the reference tail.

At a signed-root visit, (9) or (11) supplies s_t^0 exactly and (16)
supplies its precise history correction. In particular

    |s_t|<=2t-3+4*floor((t-2)/3).                   (18)

This improves both the earlier 6t-11 estimate and the intermediate
nonconsecutive-event bound 2t-3+4*nu_t. The initial t=2 bound remains one.
More usefully, (16)-(17) confine all memories to at most 2*kappa_t+1
integers centered at the known formal value, even if that formal
value is close to its worst-case magnitude. For each such memory,
the lifted height gives at most three normalized values in [-1,b],
spaced by m. Hence the full frontier satisfies

    scalar values <= 3*(2*kappa_t+1),
    normalized rows <= 24*(2*kappa_t+1),
    raw rows <= 48*(2*kappa_t+1).                   (19)

These bounds are valid after endpoints; they do not assume a common
residue modulo m or free second carries. The normalized bound can
be combined with 8(b+2), and the sharper bound 16 still applies before
the first boundary. The normalized bound in (19) is at most 16t-8.
The seed itself has only two normalized rows.

As a direct application, the sufficient early A/D extinction interval
from the lifted-memory theorem may use

    16*(2t-3+4*kappa_t) <= m                         (20)

in place of 16*(6t-11)<=m. At an even reference A phase, also require
21m/32<=r<=43m/64; for D complement r. The proof is unchanged once
|s_t|<=m/16 holds for every history. This improves the sufficient
time window; it still does not prove that every reference visits
the interval within that window.

## A failed bound-and-congruence shortcut in a qualifying base

Base b=887 has m=443, N=1781, P=102. Its unique signed-root visit in
the first critical half-arc is epsilon=-1 at j=90. Its reference is
D with r=885, and (9) gives the formal memory s_90=9. The exact
incoming-superset pulse tail is already empty before this visit; the
following test therefore deliberately starts a new relaxed frontier
there and does not claim root-to-seed reachability.

Replace the exact memory by s=-71. This satisfies the same residue
modulo eight as 9 and the necessary magnitude bound |s|<=2j-3=177.
The two legal normalized values are 185 and 628. Give each value all
legal source first carries, second carries, and pending-digit fibers.
The full raw continuation to J=100 survives. Its successive scalar
sets are

    90: {185,628},   91: {259},       92: {180,623},
    93: {272},       94: {152,595},   95: {330},
    96: {34,477},    97: {125,568},   98: {442,887},
    99: {194,637,639},               100: {303}.     (21)

The reference value at J is 110, so the surviving row is not normalized
to the reference. An exceptional target b=887 occurs at phase 98;
raw carry legality must therefore be retained after that point. The
companion independently replays complete raw columns and records an
actual raw witness for (21).

For comparison, the analogous relaxed frontier with the exact formal
memory s=9 becomes empty at phase 100. These two finite controls do
not prove a universal root-to-J theorem. They show that the compulsory
root visit, the original linear memory bound, and the phase congruence alone
do not eliminate all relaxed tails. Any argument using this visit
must retain more of the digit count, or more of the earlier reachable
history. In particular (21) is not a counterexample to third reset:
the substituted memory -71 is not the formal critical-seed value.
Its difference from 9 is -80, which also lies within the correction
range allowed by (17) at phase 90. That numerical compatibility does
not exhibit a critical-seed history producing twenty signed switches.

## Finite controls and reproduction

The companion checks (2), (5), (9), (11), and (13) on the same explicit
19 small qualifying bases used in the frozen pulse controls, now for
their full formal reference cocycles and signed-root arithmetic. This
is a new arithmetic control, not a rerun or extension of the old tail
search. Both signs and both phase parities occur. The memory at the
root can be positive or negative; no monotone sign rule is inferred.

The base-887 substituted-memory control uses the independent raw
sum/difference column solver. It is labelled as a relaxed initialization
and cannot establish critical-seed reachability or an ordinary Lychrel
trajectory. No finite agreement is used as the unbounded proof.
The companion also exhausts raw columns from exceptional source rows
in odd bases 3 through 31, checking the no-successive-switch lemma
whenever the required output differs from b-1.
It checks all 16 potential inequalities exactly; the table and the
telescoping argument provide the unbounded correction theorem.

    python3 -B scripts/validate_odd_pulse_critical_root_cocycle.py

All earlier checkpoint files remain unchanged. The open step is to
connect the exact quotient digit count and any exceptional-history
corrections to the surviving occupancy language strongly enough to
exclude every qualifying tail before J.
