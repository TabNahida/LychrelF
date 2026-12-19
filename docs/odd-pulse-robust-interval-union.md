# A four-interval robust extinction region and exact half-orbit counting

## Result

The seed-memory congruence permits a substantially larger fatal region
than the earlier three-A interval. Let b=2m+1, m=3 modulo four, and
let S>=1 satisfy

    m>=9S+24.

At an even phase t, assume every actual incoming raw path has an odd
memory s with |s|<=S and the exact lift 2rho=2r+s+hm, h odd. Suppose
the reference and its next three states belong to the usable interior
pulse segment. If the reference is class A or C and

    (7m+S-6)/16 <= r <= (11m-S-8)/16,              (1)

then the complete outer frontier is empty by t+3. The same result holds
in classes D or B when the complemented value 2m-r satisfies (1).
Arbitrary earlier boundary histories are allowed, as are ordinary and
exceptional source values at phase t.

For the existing memory budget S=m/16, m>=55 suffices. The interval is

    (113m-96)/256 <= r <= (175m-128)/256.           (2)

Its width is 31m/128-1/8. The four coordinate intervals obtained from
A, C and their complements are disjoint and antipodally symmetric.
That symmetry also eliminates the time-prefix Fourier loss when
counting their visits in the critical half-arc. These are sufficient
local and counting statements, not an unconditional extinction theorem
for every odd base or an ordinary Lychrel construction.

## 1. The congruence retained from the critical seed

Use the frozen raw normalization rho=p+e-f and switch z=E-f. Every
actual raw edge obeys

    rho+rho'=y+(2m+2)z,
    rho'=tau(y-rho), -1<=y-rho<=2m+1,              (3)

where tau exchanges -1 and 2m+1 and fixes ordinary values 0,...,2m.
The phase-dependent smaller output is

    C=3m+1-md-r-c-D                 at even phases,
    C=m-1-r+(3m+2)d                 at odd phases, (4)

and y is C or C+m. The stationary first carries are (c,d), and D is
the next high first carry.

The [all-history memory law](odd-pulse-lifted-memory.md) proves that
at every even phase

    s-2d=3 modulo four.                            (5)

Exceptional history adds multiples of four, so it does not invalidate
(5). In classes A and C, d=0 and hence s=3 modulo four. After
complementing classes D and B, d becomes zero and s becomes -s,
which again is three modulo four. This congruence is the substantive
extra information used below; a symmetric absolute memory bound alone
would leave a genuine exceptional branch.

Throughout the proof we eliminate a scalar overapproximation of all
raw columns using (3). We never assert that its arbitrary continuations
are raw realizable. This direction of implication remains valid after
all boundary contacts.

## 2. Possible initial heights and the two reference itineraries

Set

    Rlo=(7m+S-6)/16, Rhi=(11m-S-8)/16.

For r in this interval and |s|<=S, h<=-3 gives

    rho<=(-13m+7S-8)/16<-1,

whereas h>=5 gives

    rho>=(47m-7S-6)/16>2m+1.

Thus every legal source has h in {-1,1,3}. The source itself need not
be interior. These estimates follow from m>=9S+24 and include all
raw first and second carry fibers at each possible rho.

Write the current first pair as (c,0), c in {0,1}. The stationary
recurrence is

    r'=2m(1+d)-2r-c-D+2d.

There are two ordinary reference cases:

* Lower case: 2r+c<=m-2. The next classes are B, D, C and

      r1=2m-2r-c-1,
      r2=4r+2c+3,
      r3=4m+1-2r2.

* Upper case: 2r+c>=m. The next two classes are A, A and

      r1=2m-2r-c,
      r2=4r+2c-2m.

  The third high carry D3 may be zero or one.

The missing equality 2r+c=m-1 has no ordinary next state: choosing
D=0 or D=1 puts r1 outside the respective A or B range. The equality
2r+c=m in the upper case would subsequently give r2=0 and is excluded
by the assumed interior reference segment. The bounds in (1) put all
other successors in the stated classes whenever the segment is legal.
For instance the lower-case r2 exceeds 3m/2+1, forcing the next class
to be C; upper-case r1 exceeds m/2 and r2<m, forcing the two A states.

The next sections retain both cases, including the reference transition
near r=m/2. Discarding an extra initial height in that region would
incorrectly create a gap in the theorem.

## 3. Lower case: a full occupancy contracts and then dies

In the lower itinerary (4) gives

    C0=3m-r-c,
    C1=2m+2r+c+2,
    C2=2m-4r-2c-3.

Define

    a=(3m-4r-2c-s)/2,
    B=(-m+8r+4c+s+4)/2,
    G=(7m-16r-8c-s-10)/2.                         (6)

The first-column differences, over all h in {-1,1,3}, are among
a,a+m,a+2m,a+3m. The stated bounds give 2<=a<=m-1, so the last
two are outside [-1,2m+1], while a and a+m are strictly interior.
This is an overapproximation even if only one initial height is present.

At the second column the differences are B, B+m, and B+2m, with B+m
possibly repeated. More precisely a gives B+m and B+2m, while a+m
gives B and B+m. The bounds give

    m+2<=B<=2m-1.

Thus only B survives. At the third column the larger difference is G,
and the other is G-m. Equation (1), using the least possible c and
s, gives G<=-2. Both differences are outside the full legal range,
including the exchanged endpoints. The tail is empty after three
columns.

For the intermediate estimates, the lower reference condition implies
4r+2c<=2m-4, hence a>=(m+4-S)/2. The lower interval endpoint gives
a<=(5m+3S+6)/8 and B>=(5m-S+2)/4. The same reference condition
gives B<=(3m+S-4)/2. Each advertised bound follows from m>=9S+24.
Thus this case does not rely on an empirical occupancy word.

## 4. Upper case: the residue removes the exceptional escape

Here

    C0=3m+1-r-c,
    C1=2r-m+c-1,
    C2=5m+1-4r-2c-D3.

Put

    alpha=(5m+2-4r-2c-s)/2,
    beta=(8r-5m+4c+s-4)/2,
    gamma=(15m+6-16r-8c-s-2D3)/2.                 (7)

The first-column candidates are alpha-m, alpha, alpha+m, alpha+2m.
The last two are illegal because alpha>=m+2, and alpha<=2m-1.
The extra value alpha-m can arise only from initial height h=3.
Both retained values are strictly interior, even if the source was a
boundary row.

From alpha the second differences are beta-m and beta. From alpha-m
they are beta and beta+m. The bounds give

    -(m+S+4)/2<=beta<=(m+S-8)/4<=m-2.

Most importantly, beta is even: the numerator in (7) is zero modulo
four because m=3 and s=3 modulo four. Therefore a negative beta is
at most -2, and the exceptional difference -1 never occurs. The
difference beta-m is at most -2 as well. Every survivor from alpha
has normalized value beta in [0,m-2]. An ordinary target beta=0 is
allowed and retained.

By the upper endpoint in (1), using c<=1, s<=S, D3<=1,

    gamma>=2m+2.

The next differences from beta are gamma and gamma+m, both illegal.
This disposes of all ordinary-boundary beta=0 paths as well.

It remains to include the extra path from initial h=3. Its only new
second target is beta+m, which is strictly interior under the bounds
above. The existence of that initial height gives

    2r+s<=m+2, hence r<=(m+S+2)/2.

On such a history, regardless of its carries,

    gamma-m>=(5m-9S-20)/2>=2m+2,

where the last inequality is exactly m>=9S+24. Thus its third
differences gamma-m and gamma are also illegal. This completes the
proof across the entire interval, without a gap around r=m/2.

## 5. Why the modulo-four condition cannot be dropped

A tempting weaker proof retains only |s|<=S and tries to merge the
two-column and three-column regions. It fails at beta=-1, because
that difference is exchanged to rho=b rather than erased.

For example take m=443, S=27, even reference A with r=275, and
s=17. These values satisfy the interval and absolute-memory bounds,
but s=1 modulo four violates the seed congruence. A legal local raw
path has normalized values

    505 -> 550 -> 887 -> 228,

and outputs 1055, 549, 1115. The second difference is -1, so it
reaches the positive exceptional value 887. The companion records
an actual raw lift, not merely this formal scalar path. This example
does not describe a seed history. It shows why (5) is needed in a
local theorem that starts from arbitrary raw fibers.

The earlier approach also excluded h=3 uniformly above r=m/2.
That is unjustified when s is negative. Section 4 retains that height
and uses its own source-legality inequality to kill the extra branch.
Both discarded shortcuts are recorded because they identify precisely
which endpoint information makes the expanded interval valid.

## 6. Four disjoint intervals and their size

Let l=ceil(Rlo), u=floor(Rhi). In w coordinates define

    I_C=[l+2,u+2],
    I_A=[l+2m+6,u+2m+6],
    F=I_C union I_A union (-I_C) union (-I_A) modulo N.             (8)

The four intervals are disjoint and do not wrap through zero. The
first two correspond to C and A; the antipodes correspond to B and D
with r complemented. On the valid reference segment, every even-phase
visit to F is a three-column fatal visit under the memory budget.
The exceptional residue congruence is preserved by complementation.

The number of integers in each positive interval is at least
m/4-S/8-9/8. Consequently

    |F|>=m-S/2-9/2.

For S=m/16 this becomes

    |F|>=(31N-855)/128.                            (9)

Let U_F count the units in F. Applying interval inclusion-exclusion
to all four components yields the explicit useful lower bound

    U_F/phi(N)>=|F|/N-4*2^omega(N)/phi(N).          (10)

Neither the interval size nor the unit lower bound asserts that a
particular multiplicative orbit visits F; that is the separate counting
step below.

## 7. Antipodal symmetry removes the time Fourier loss

For a qualifying reference put K=<4>, |K|=P=L/2. Since

    4^(P/2)=(-2)^P=-1 modulo N,

the indicator of F on any unit coset cK has period P/2 in its time
index. In particular exactly half of its full-period hits occur among
any P/2 consecutive indices. This is an identity, not a discrepancy
estimate.

Suppose B_I is any valid bound for the sum of a nonprincipal character
modulo N over one integer interval. Normalized subgroup extension gives

    |#{h in K: c*h in F}-P*U_F/phi(N)|<=4B_I.       (11)

The principal extension contributes the stated main term, and each
nonprincipal extension contributes at most the four-interval bound.
Dividing (11) by two, the first P/2 even-phase points of the critical
reference have at least

    (L/4)*U_F/phi(N)-2B_I                          (12)

hits. There is no prefix Fourier l1 factor.

For the reference coordinates w_(2+2j)=-3*4^j, these P/2 points
occupy phases 2,4,...,P. The usable three-column starts stop at P-6.
Removing the final three points costs at most three hits. In fact it
costs at most one: phase P is critical D with r=m, outside F, and
phase P-2 is the complement of the frozen A(-2) state, with class A
and r=(m-3)/4, also outside F. Only phase P-4 can remove a hit.
Therefore a sufficient encounter condition is

    (L/4)*U_F/phi(N)>2B_I+1.                       (13)

If desired, replacing the final one by three uses only the simpler
endpoint-free subtraction. The frozen critical-window table supplies
the sharper one used here.

With the inherited interval character estimate one may use
B_I=2*2^omega(N)*sqrt(N)*(1+log N). Any separately proved refinement
can be substituted directly into (13). The proof above does not assume
one that has not yet been independently reviewed. The encounter and
memory hypotheses together imply extinction by J-1 and its usual
fixed-prefix reset consequences. No location relative to a local root
window is asserted.

The now [independently reviewed conductor refinement](odd-pulse-conductor-refinement-review.md)
allows B_I=2sqrt(N)(1+log N) and
phi(N)>=2^omega(N)sqrt(N). For S=m/16, (9)-(10) give

    U_F/phi(N)>=31/128-855/(128N)-4/sqrt(N).

At N>=2^52 this is greater than 6/25: the main-term difference is
31/128-6/25=7/3200, and the two error terms are already smaller
at the cutoff and decrease thereafter. The same conductor theorem
establishes |s_t|<m/16 throughout the usable half-arc at that cutoff,
independently of the lower bound on L used for its older encounter
argument. Thus the following is an immediate strengthened global
corollary of the expanded region:

    N>=2^52 and
    L>(200/3)*sqrt(N)*(1+log N)+50/3               (14)

suffice for pulse extinction by J-1, in either root parity. Indeed
(L/4)*(6/25)>4sqrt(N)(1+log N)+1 is exactly the length inequality
in (14). All required size conditions, including m>=55, hold at
this cutoff. This improves the length condition without asserting
that every qualifying orbit is long enough.

## 8. Exact bounded controls

```sh
python3 -B scripts/validate_odd_pulse_robust_interval_union.py
```

The new companion tests the complete incoming raw fibers, including
initial exceptional values and intermediate ordinary boundaries, on
selected small half-bases and memory budgets. It uses the frozen
independent sum/difference column solver, checks the two reference
itineraries and all scalar bounds, verifies the four-interval symmetry,
and records the invalid-residue counterexample. It also checks the
exact half-orbit counting identity in selected arithmetic controls.
No old tail scan or historical suite is rerun. The all-parameter
proof is Sections 1-7; these controls check its implementation and
preserve the endpoint cases that motivated it.
