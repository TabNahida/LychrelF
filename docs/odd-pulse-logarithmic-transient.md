# A logarithmic transient in the isolated odd-base pulse tail

## Statement and scope

This note proves an exact closed form for an initial segment of the
one-row tail in [the pulse-memory reduction](odd-pulse-memory.md).
The result rules out a base-independent constant bound on extinction
of that reduction's incoming-superset tail. It does not disprove
extinction before the second critical boundary, prove a failed third
reset, or produce a root-reachable counterexample. Those distinctions
matter because the tail starts from an incoming superset.

Write b=2m+1, where m>=27 and m=3 modulo four. At relative phase two
start the critical-A reference and the inner first carries at

    reference (c,d,k)=(0,1,2m-2),   inner (a,d*)=(0,0),
    outer q=(1,0,e,(m-1)/2),        e in {0,1}.          (1)

Here k is the reference raw pending digit. Its normalized value is
r=k+d-c. The outer q=(a,d,e,rho) stands for its complete legal raw
fiber, as in the pulse-memory reduction. Define

    z_t=3*2^(t-2),   H_t=2z_t-2t-1,   t>=2.           (2)

Let T>=3 satisfy

    H_T+6 <= m.                                      (3)

The following are the exact projected frontiers, for every 2<=t<=T:

* At t=2, the two rows in (1).
* At odd t>=3, the two rows (0,1,e,(m+H_t)/2).
* At even t>=4, the four rows
  (1,0,e,(m-H_t)/2) and (1,1,e,(3m-H_t)/2).

In every case e ranges independently over zero and one. Every listed
row represents its whole raw fiber, and every rho is strictly between
zero and 2m. The retained inner first carries stay (0,0). The reference
is exactly

    t even: (c,d,r)=(0,1,2m+2-z_t),
    t odd:  (c,d,r)=(1,0,z_t-2).                     (4)

The theorem is local and does not require stationary positivity or
two critical sites. If those hypotheses hold, it applies to the exact
incoming-superset tail used in the proposed sufficient extinction
argument.

## Reference and output calculation

H_t is strictly increasing for t>=2, since

    H_(t+1)-H_t=2z_t-2 > 0.                          (5)

For t>=3, (3) implies z_t<=m-1: indeed
H_t+6-z_t=z_t-2t+5>=5. At t=2 this follows from m>=27.
Thus all reference pending digits in (4) stay inside their B and C
class ranges. Substitution into the reference recurrence

    k'=b(1+d)-2k-1+c-2D                             (6)

gives (4), with alternating first carries. This also follows from the
coordinate w_t=-3*(-2)^(t-2) modulo N=4m+9; equation (6) directly
checks the carries and avoids treating a modular coordinate as a
carry path without checking its range.

All target normalized reference values, from phase three onward, are
even; the phase-two seed has value 2m-1. Therefore the inner update
A=d*, D=(r'-a) modulo two keeps its first carries at (0,0), starting
from (1). The two legal outputs available to the outer row are

    {C_t,C_t+m},
    C_t=z_t-1       when t is even,
    C_t=m+1-z_t     when t is odd.                   (7)

This is the two-symbol reduction's formula C=(r'-a-D)/2+b*d*,
with (a,d*)=(0,0). Its full-fiber lifting argument supplies the inner
row independently for each selected output.

## Interior inverse-column lemma

Suppose a normalized source (a,d,e,rho) has 1<=rho<=2m-1 and an
output y gives 1<=q=y-rho<=2m-1. Then its complete projected target
set is

    (d, (q-a) mod 2, E, q),   E in {0,1}.           (8)

To prove this from raw columns, let f be the source high second carry.
The normalized inverse law rho'=tau_b(y-rho) gives rho'=q; since q
is interior, the next low second carry is E=f. Put s=u+v=q+2mf.
A first-carry switch A!=d would force |u-v|>=b-1. The only legal
possibility then has s=b-1=2m, which is incompatible with interior q.
Hence A=d. The parity equation gives D=(q-a) modulo two, and

    x=bd+(q-a-D)/2+mf,
    u=(q+a-D)/2+mf,
    v=(q-a+D)/2+mf.                                 (9)

For both f=0 and f=1 these are integral and satisfy 0<=x<=4m and
0<=u,v<=2m. The second low digit is q+e-f, the target pending digit
is q-f+F, and the source pending digit is rho-e+f. Their ranges are
legal for every e,f,F. Thus both E values are available and every
target raw fiber is reached. This proves both necessity and
sufficiency of (8).

Equation (8) is used only when the stated strict interior bounds hold.
An output difference below -1 or above b has no edge. Differences
-1 and b must instead use the endpoint exchange tau_b; they cannot
be discarded as if (8) covered them.

## Exact induction on the frontier

At t=2, C_2=2. The two candidate target normalized values are
(5-m)/2 and (m+5)/2. The first is below -1; the second is strictly
interior. It equals (m+H_3)/2 because H_3=5. Equation (8) gives
first carries (0,1) and both e values.

Suppose t is odd and its asserted two-row frontier holds. Subtracting
rho=(m+H_t)/2 from (7) gives the two next values

    (m-H_(t+1))/2,   (3m-H_(t+1))/2.                (10)

Condition (3) puts both strictly in (0,2m). The first is even and
the second is odd because m=3 modulo four and H_(t+1)=3 modulo
four. Formula (8) therefore gives exactly first carries (1,0) and
(1,1), respectively, with both e values.

Suppose next that t>=4 is even. From its lower rho, the two candidate
values are

    (H_(t+1)-m)/2,   (H_(t+1)+m)/2.                 (11)

From its higher rho, they are

    (H_(t+1)-3m)/2,  (H_(t+1)-m)/2.                (12)

The second value in (11) is strictly interior. All other values are
at most -3 by (3), so there are no discarded endpoint-exchange
branches. The surviving target is even, because H_(t+1)=1 modulo
four. Formula (8) gives first carries (0,1) and both e values,
completing the induction. These computations also prove that the
frontiers have their entire raw fibers, not just matching scalar
values.

## Consequence for a fixed extinction window

For each fixed T, the prime-power family

    b_k=(1781^k-7)/2,  m_k=(1781^k-9)/4,  k=1 mod 4

eventually satisfies (3). The frozen [family theorem](odd-prime-power-families.md)
proves that these bases are stationary-positive, have exactly two
critical sites, and satisfy v2(b_k+5)=2. Their critical separation is
d_k=102*1781^(k-1), which eventually exceeds T+2. The incoming-superset
tail in the exact reduction is therefore still nonempty at phase T
for infinitely many qualifying bases. No constant phase can uniformly
empty that tail.

This is compatible with extinction before d_k-2. The guaranteed
nonempty prefix has length logarithmic in m: H_t=3*2^(t-1)-2t-1.
Consequently the next proof must accommodate a transient whose length
grows with the base. The closed form also permits exact fast-forward
to the last phase satisfying (3), without enumerating those columns.
It does not give a new upper bound on extinction after that phase.

## Why the margin is retained

Replacing (3) merely by H_t<m would be incorrect. At t=5, m=39,
one has H_5=m-2. The actual normalized frontier contains rho=b=79,
in addition to rho=38. This comes from the legitimate difference
y-rho=-1. Likewise t=6, m=83 has H_6=m and reaches rho=0 with
additional first-carry choices. These local examples are outside the
stationary-positive two-critical hypothesis; they show why an
unconditional local induction cannot erase endpoint branches.

The margin six is sufficient and intentionally not claimed sharp.
No arithmetic argument excluding threshold endpoints in every
qualifying two-critical base is supplied here.

## A sufficient three-column extinction interval after the transient

The closed prefix leaves a smaller follow-up problem. Here is an exact
sufficient condition for extinction later, with an explicitly retained
integer discrepancy. Suppose t is even, the reference is in class A,
and write r for its normalized value. Assume the current outer scalar
frontier is contained in

    {r+(s-m)/2, r+(s+m)/2},                          (13)

where s is odd. The frontier need not contain every first-carry pair
or second carry. Put

    r_0=r, r_1=2m-2r, r_2=4r-2m, r_3=6m-8r,
    alpha=(5m+2-4r-s)/2,
    beta =(8r-5m-4+s)/2,
    gamma=(15m+6-16r-s)/2.                          (14)

The following exact inequalities suffice:

    1 <= r_i <= m-1                    for i=0,1,2,3,
    1 <= r+(s-m)/2 <= r+(s+m)/2 <= 2m-1,
    m+2 <= alpha <= 2m-1,
    1 <= beta <= m-2,
    gamma >= 2m+2.                                 (15)

Then the outer tail is empty at phase t+3. No assumption about its
raw carries is omitted: this is an extinction proof from a scalar
overapproximation, so eliminating all candidate normalized values
eliminates every raw row.

To prove it, the first line of (15) makes all four reference boundaries
interior A states. Thus the next three smaller output symbols are

    C_0=3m+1-r, C_1=m-r_1-1, C_2=3m+1-r_2.          (16)

These follow by substituting the even/odd first-carry discrepancy
from the frozen tail reduction. Subtracting (13) from {C_0,C_0+m}
gives only alpha, alpha+m, alpha+2m. The second and third exceed
b=2m+1 by (15), so only alpha can survive. At the next column the
two differences are beta-m and beta. Since beta-m<=-2, only beta
can survive. The final two differences are gamma and gamma+m,
both exceeding b. The next frontier is empty. Every discarded value
is outside [-1,b], so no endpoint exchange is lost.

One simple nonempty interval satisfying (15) is

    m>=35, |s|<=m/16, 21m/32 <= r <= 43m/64.         (17)

For example alpha lies between 9m/8+1 and 39m/32+1, beta between
3m/32-2 and 7m/32-2, and gamma is at least 67m/32+3. The reference
values and both source values are interior throughout this interval.
These bounds directly imply (15), with integer rounding supplied
by odd m and s. Condition (15) is less restrictive than (17); in the
certified base-887 tail it applies at relative phase 26 with
(m,r,s)=(443,301,15), giving alpha=499, beta=102, gamma=910 and
extinction at phase 29.

Complementing all digits and carries gives the corresponding D-block
condition. Under that transformation r becomes 2m-r and s becomes -s.
For example the base-4911 tail at relative phase 30 gives the A model
(m,r,s)=(2455,1653,-33), predicting its extinction at phase 33.

The exact discrepancy s in (13) is not assumed uniformly small.
While a tail remains interior, all normalized values have a common
residue modulo m; equation (14) of the frozen pulse-memory note
describes the accumulated carry discrepancy. Establishing a controlled
discrepancy at an eventual visit to (15), or replacing this condition
by a complete extinction argument, remains open. No assertion is made
that every qualifying reference must encounter this interval. This
conditional result identifies a concrete orbit-avoidance question
without replacing it by a numerical frequency claim.

## Reproduction and evidence

The companion module implements (2)-(4), (7), and the exact safe
frontiers. Its tests independently advance complete raw fibers with
the frozen sum/difference column verifier. They compare full normalized
frontiers across bounded small parameters and selected large family
members, including the two endpoint counterexamples. The unbounded
statement rests on the algebra above, not extrapolation from controls.

    python3 -B -m unittest tests.test_odd_pulse_logarithmic_transient -v

All earlier research files remain unchanged. This note makes no claim
about ordinary reverse-and-add Lychrel existence or novelty.
