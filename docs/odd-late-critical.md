# Three-map finite entry in infinitely many odd bases

## 1. A constructive exception to a two-layer temporal bound

Let k>=3, b=3*2^k-1, m=(b-1)/2, and N=2b+7. Suppose b is
stationary-positive in the frozen auxiliary-Q classification. Let S be
its stationary root word, of length L radial pairs. There is an explicit
necessary prefix chain

    W3 -> W2 -> P -> S

in which P, W2, and W3 are all different from S. The word P is the
length-one interval pulse at a critical site of phase L-k-2. This
constructs a nonempty third avoiding prefix language uniformly over
this dyadic base family. It is not an upper bound on avoiding depth.

In particular, infinitely many bases satisfy the hypothesis and have
exactly one critical site:

    k=360*r+9,  b=3*2^(360*r+9)-1,  r>=0.             (1)

For every stationary-positive base in the displayed dyadic family with
k>=4, the chain has an explicit compatible finite center. Appending one
source radial pair gives an actual retained-width Q source of width
2L+2 whose first S entry is exactly at time three. The appended pair sum
is m for even k and 3m+1 for odd k. In particular this supplies actual
finite delayed-entry examples in every member of the infinite family (1).

These are an infinite obstruction to extending the frozen two-map entry
bound from b=1 modulo 4 to all odd bases. The construction does not claim
that width 2L+2 is minimal, or that three is a uniform maximum entry delay
in these bases. It does not prove arbitrary Q termination or construct an
ordinary Lychrel number. No novelty claim is made.

## 2. Locating the late critical site

The frozen modular coordinate satisfies w_next=-2w modulo N,
2w_root=5, 4w_A=-3, and 4w_D=3. Here

    N=3*2^(k+1)+5,
    3*2^(k+2)=-10 modulo N.

Consequently (-2)^(k+2) takes critical A to the root when k is even,
and critical D to the root when k is odd. Since N is odd and coprime
to 5, the root is a unit, and its period L is the order of -2 modulo N.
If L<=k+2, then

    0 < |(-2)^L-1| <= 2^(k+2)+1 < N,

contradicting its divisibility by N. Thus L>k+2, and the indicated
critical site is at phase i=L-k-2. The first two non-root states are
B(r=2m-1) and C(r=4), neither critical for m>=11. Hence i>=3.
There are at least three ordinary columns before the pulse, so the
splicing operation below has a preceding edge.

The valuation v2(b+5)=2, since b+5=3*2^k+4 and k>=3. The backward
reference states at phases i-2 and i-1 are D and C for critical A,
and their complements A and B for critical D.

## 3. The reference suffix and its complementary version

It suffices to construct a local critical-A model. Put j=phase-i.
Use the following normalized reference values r=p+e-f:

| j | Reference first carries | r_j |
| --- | --- | --- |
| -2 | D=(1,1) | (7m+3)/4 |
| -1 | C=(1,0) | (m-1)/2 |
| 0 | A=(0,0) | m |
| 1 | A=(0,0) | 0 |
| even j, 2<=j<=k+1 | B=(0,1) | 2m+2-3*2^(j-2) |
| odd j, 3<=j<=k+1 | C=(1,0) | 3*2^(j-2)-2 |
| k+2, k even | A=(0,0) | 1 |
| k+2, k odd | D=(1,1) | 2m-1 |

The reference pending digit is p=r-d+c, and its second carries are
(e,f)=(1-c,1-d). The stationary recurrence verifies this table directly.
The B values lie in [m+1,2m-1] and the C values in [1,m-1]. There is
no further critical site in this suffix.

For odd k complement every first and second carry bit, replace every
digit p by 2m-p, every normalized value r by 2m-r, and every input or
output pair sum x by 4m-x. This transforms the critical-A model into
the critical-D suffix ending at the actual root A(r=1). The raw column
equations are invariant under this operation. For even k the displayed
A model already ends at that root. Complementation is applied only to
the local model; the preceding global root path is the actual stationary
one in either case.

## 4. Constructing W2 -> P

In the critical-A model, P subtracts m from S at j=-1 and j=0.
Its inverse path has normalized values

    rho_j=r_j-m*[j=0].                               (2)

Thus rho is zero at j=0 and j=1, and is interior at every other local
phase. Choose its first carries as follows:

    j=-2,-1: the reference first carries;
    j=0,1:   (1,0);
    2<=j<=k+1: (0,0);
    j=k+2:   (0,1).

Choose the second high carry f_j by

    -2<=j<=1: f_j=1;
    2<=j<=k-1: f_j=1 for even j, 0 for odd j;
    f_k=k mod 2,  f_(k+1)=1-(k mod 2),  f_(k+2)=0.   (3)

Set e_-2=0, e_j=f_(j-1) at every later phase, and p_j=rho_j-e_j+f_j.
The two edges entering j=0 and j=1 keep first carries (1,0), instead
of exchanging them. Each has input x=2m, first-sum digits (0,2m), and
second-sum digits (0,0); all four relevant second carry bits equal one.
These are genuine first-carry switches. They explain why the even-m
first-carry rigidity argument cannot eliminate this chain.

Every other edge uses the nonswitch rule

    A=d,  E=f,  D=(rho_next-a) mod 2,
    x=(rho_next-a-D+2b*d+2m*f)/2.                    (4)

All its target normalized values are interior. The ordinary digit
bounds for (4) therefore hold; Section 6 gives the general elementary
check. Its emitted output is rho_j+rho_(j+1), exactly P_j.

The preceding stationary path needs only one boundary adjustment.
At j=-2, its reference second carries are (0,0), whereas the constructed
path uses (0,1), with pending digit increased by one. Change only the
target high second carry on the preceding stationary edge. That edge's
input and output are unchanged. The new pending digit is legal because
(7m+3)/4+1<=2m for m>=11. Apply the complementary adjustment in the D
case. All earlier columns remain the literal stationary path.

## 5. Constructing W3 -> W2

Write z for the outer normalized carry value in the critical-A model.
The following exact values close its entire remaining prefix:

    z_-2=(7m+3)/4,
    z_-1=(3m-1)/2, z_0=(m+1)/2, z_1=(3m-1)/2,

    z_j=m/2+(-1)^j*(j+1/2-3*2^(j-2)),  2<=j<=k.   (5)

At the final two phases choose

    k even: z_(k+1)=(m-1)/2-k,
            z_(k+2)=(m+1)/2+k;
    k odd:  z_(k+1)=(m+1)/2+k,
            z_(k+2)=(m-3)/2-k.                     (6)

The outer second carries are constantly zero. Start its first carries
at (1,1), and propagate them by (4), with rho replaced by z. Its pending
digit is z itself. At the local initial phase this is exactly the
stationary carry state, so the outer path splices without a boundary
adjustment. For the D case complement this entire local outer path;
its second carries are then constantly one and its initial reference
state is A.

Here is the exact recurrence check. The inputs of the preceding lower
path, for the edges from phases -2,-1,0,1, are respectively

    (13m+1)/4,  2m,  2m,  2m-1.

They equal z_j+z_(j+1). For 2<=j<=k-1 they are

    x_j=m+(-1)^j*(3*2^(j-2)-1),                    (7)

and (5) again gives x_j=z_j+z_(j+1). At j=k and k+1 they are

    k even: (m-1)/2, m;
    k odd:  (3m+1)/2, m-1.

These are precisely the sums from (5)-(6). Thus the outer raw path
emits every required W2 symbol, not merely a congruent residue.

All z values are strictly between zero and 2m. For 2<=j<=k, the quantity
3*2^(j-2)-j-1/2 is positive and increases with j. Its maximum is m/2-k.
Equation (5) therefore gives k<=z_j<=m-k. The remaining endpoint
inequalities follow from

    m=3*2^(k-1)-1 > 2k+3,  k>=3.                    (8)

At k=3 this reads 11>9; passing from k to k+1 preserves the strict
inequality because m_next=2m+1. Equations (6), including the last
odd-k value, are consequently positive and below 2m. Complementation
preserves strict interiority. These inequalities have no upper bound
on k and do not rely on sampled exponents.

Finally all three words preceding S differ from S. P differs at its
two pulse positions. At the first modified column j=-2, the A model
has W2-S=m and W3-S=(m-1)/2; the D model has their negatives. These
differences are nonzero. The frozen interval theorem proves P->S;
the finite controls additionally retain and replay that first carry
path explicitly.

## 6. The elementary interior-column lemma

For any first source carry bits a,d, any second high source bit f, and
an integer 0<rho_next<2m, put A=d, E=f and D=(rho_next-a) mod 2.
Formula (4) is integral. Its two first digits are

    u=(rho_next+a-D)/2+m*f,
    v=(rho_next-a+D)/2+m*f.

Both are in [0,2m]. With arbitrary second source low carry e and target
high carry F, the second digits are rho_next+e-f and rho_next-f+F;
both are in [0,2m] because rho_next is interior. The input x is also
in [0,4m]: the apparent lower violation would need a=1,u=0, which
the displayed formula forbids; the apparent upper violation would
need a=0,u=2m, which strict interiority forbids. Hence all columns used
above are legal. The two zero-target switch columns were checked
separately in Section 4. This proves the construction for unbounded k.

## 7. An infinite positive family with one critical site

For k=360*r+9, N is divisible by both 17 and 181. Indeed k+1 is 10
modulo 8 and modulo 180, and

    3*2^10+5=3077=17*181.

The signed powers of two modulo 17 are

    {1,2,4,8,9,13,15,16},

which exclude 5. A signed power of two cannot equal 5 modulo N,
so the frozen classification proves stationary positivity.

The order of -2 modulo 17 is 8, and its sole exponent giving -1 in
one period is 4. Modulo 181 its order is 180 and that exponent is 90.
An exponent giving -1 modulo N would consequently be both divisible
by four and equal to two modulo four, a contradiction. Thus -1 is
absent from the root multiplier subgroup. Critical A and D have
opposite, unit coordinates; the root orbit cannot contain both. The
late critical site already constructed exists, so there is exactly one.
The interval theorem therefore supplies exactly three possible first
intermediate words (lengths zero, one, and two), while the length-one
word has the double predecessor constructed here. The family (1) is
strictly increasing and infinite.

## 8. Exact terminal stacks and compatible finite centers

The necessary paths above can be closed simultaneously. Order the three
rows as W3->W2, W2->P, P->S. The last row ends at (0,0,1,1,1): in its
one-step pulse construction the last two second high carries are both
one, and its terminal normalized value is one.

The outer terminal first carries follow from a parity calculation, so
the following templates are not observations from finite controls.
In the critical-A model z_2=(m-1)/2 is odd and the first carry pair is
(1,0). Every z_j for 3<=j<=k is even: reduce twice (5) modulo four,
using m=3 modulo four. Thus the first pair swaps at each phase, giving
(1,0) at even j and (0,1) at odd j. For even k the next z value is odd
and the final one is even, giving terminal first pair (0,0). For odd k
the next two z values are both odd, giving (1,1) and then (1,0) in the
A model. Complementation gives the actual terminal pair (0,1).
The second bits, pending digits, and lower terminal row follow directly
from (3), (6), and complementation.

### 8.1 Odd exponents k>=5

Set T=(3m+3)/2+k. The terminal stack is exactly

    q0=(0,1,1,1,T), q1=(1,0,1,1,1), q2=(0,0,1,1,1).

Append a source central pair x=3m+1. Set P0=m+2k+5 and H=4k+14.
Its three successive raw transitions are

| Row | Input pair | Output pair | Target carry state |
| --- | --- | --- | --- |
| 0 | 3m+1 | (3m+5)/2+k | (1,1,1,1,1) |
| 1 | (3m+5)/2+k | m+2k+7 | (0,0,1,0,P0) |
| 2 | m+2k+7 | 4k+15 | (0,0,1,1,H) |

For the first row the first digits are m,m+1 and the second digits are
1,1. For row one the first digits are Y+1,Y, where Y=(3m+5)/2+k;
its low digit is m+2k+6 and its pending digit is P0. For row two the
first digits are both m+2k+7 and both second digits are H.

The source has no further digits. Row zero therefore closes its empty
center and emits middle digit 1. Row one processes that middle: its
first digit is 2 and its second digit is 5, producing the additional
pair J=P0+5=m+2k+10. Route J through row two. Its first digits are both
J, its second digits are both 4k+20, and it emits pair 8k+34 while
reaching (0,0,1,1,4k+20). This final state closes its empty center,
giving middle digit 4k+20.

All these digits are legal under m>=2k+10. The earlier transitions only
need m>=2k+7; the final J and 4k+20 require the stated stronger bound.
At k=5, m=47>=20, and m_next=2m+1 preserves m>=2k+10 at every larger
k. Thus the bound holds for every odd k>=5, with no finite cutoff.
The four consecutive central suffixes, written as (pair list; middle), are

    ([3m+1]; none),
    ([(3m+5)/2+k]; 1),
    ([m+2k+7,m+2k+10]; none),
    ([4k+15,8k+34]; 4k+20).                          (9)

The newly emitted pair J is essential. Accepting the three row endpoints
independently without routing J through the remaining row would not
establish a compatible finite trajectory.

### 8.2 Even exponents k>=4

Set T=(m+1)/2+k. The exact terminal stack is

    q0=(0,0,0,0,T), q1=(0,1,1,0,0), q2=(0,0,1,1,1).

Append source pair x=m, and put P0=m+2k+1, H=4k+3. The three raw
transitions are

| Row | Input pair | Output pair | Target carry state |
| --- | --- | --- | --- |
| 0 | m | (5m+1)/2+k | (0,0,0,0,2m) |
| 1 | (5m+1)/2+k | P0 | (1,1,0,1,P0) |
| 2 | P0 | 4k+4 | (0,1,1,1,H) |

Their first digit pairs are respectively (m,m),
((m-1)/2+k,(m+1)/2+k), and (P0,P0+1). Their second low and high
digits are respectively (2m,2m), (P0,P0), and (H,H).

Row zero closes its empty center to middle 2m. Row one processes this
middle with first digit 2m and second digit 2m-1, emitting the additional
pair J=3m+2k. Row two processes J with first digits m+2k-1,m+2k and
second digits 4k-1,4k-1. Its output pair is 8k+2 and its target is
(1,1,1,1,4k-1), which closes its empty center to middle 4k-1.
All digits are legal under m>=2k+2, which holds at k=4 (23>=10) and
persists under m_next=2m+1. The complete central suffixes are

    ([m]; none),
    ([(5m+1)/2+k]; 2m),
    ([m+2k+1,3m+2k]; none),
    ([4k+4,8k+2]; 4k-1).                            (10)

### 8.3 Actual first entry and exact scope

Let U be the third word from the constructed prefix chain, and append
the source pair x from (9) or (10). Write the resulting pair vector as V.
For each pair choose low digit a_j=min(V_j,2m), high digit b_j=V_j-a_j.
The source digits, low to high, are

    a_0 ... a_L b_L ... b_0,

with retained width 2L+2. All digits are legal. Pair sums determine the
two additions, and the explicit three-row central closures prove that
all three finite Q maps exist. Their exterior words are U,W2,P,S, in
that order. The first three differ from S by Section 5, so first entry
is exactly at time three. No earlier entry is inferred from an unclosed
prefix path.

The width grows through 2L+2,2L+3,2L+4,2L+5. Formulas (9)-(10) give
the compatible centers at all four times. The proof applies to every
stationary-positive base b=3*2^k-1 with k>=4, including the entire
infinite family (1). It proves existence of these specific finite
trajectories; it gives neither a minimal realizing width nor a uniform
maximum entry delay for arbitrary sources. The base-1535 all-width
sharpness theorem requires its separate complete-basin proof.

## 9. Exploratory branches and independent checks

An earlier complete finite scout considered all stationary-positive
b=3 modulo 4 through 2001. There were 25 critical bases. Besides the
previous base-51 and base-767 exceptions, base 1535 had a surviving
length-one word. Every length-two choice at the first selected site
became empty five phases after that site. A local unbounded affine
calculation also rejected that length-two configuration. A general
multi-pulse elimination theorem would additionally require a careful
incoming-prefix and neighboring-interval argument; no such theorem is
claimed by this package. The dyadic late-site construction was the
more productive continuation of those observations.

The producer stores local raw paths for every exponent 3 through 128,
complete stationary-prefix chains in bases 767, 1535, 3071, and 49151
(exponents 8, 9, 10, and 14), and finite center closures for every
exponent 4 through 129. The independent validator imports neither the
new constructor nor its raw-transition routine. It checks actual first
and second column equations using supplied input symbols, rebuilds the
reference orbit from frozen arithmetic, checks all first P->S paths,
recomputes the finite modular orders, and flushes the whole central
suffix through all three rows. It verifies that every center stack
matches the actual terminal prefix stack.

Three retained literal controls use integer Q arithmetic in the producer
and independent digit-array addition in the checker. Their source widths
are 134 in base 767, 722 in base 1535, and 842 in base 3071. Their four
S-prefix flags are false,false,false,true. Both the exterior prefixes and
all central suffixes are checked against (9)-(10). The exponent-14
width-5978 control was also run during discovery, with final pair sums
60,114 and middle digit 55; the smaller three controls are serialized
for inexpensive regression. Tests additionally exercise the unbounded
constructor at exponents 369 and 1000, and reject a missing generated
middle pair, a corrupted carry, and a falsified literal trajectory.

These controls verify implementation and serialization. Sections 2-8
prove the unbounded statement; the controls are not a finite substitute
for it. The initial necessary-prefix package was reviewed before its
finite-center extension. Both parity cases of the extension were then
independently checked by recomputing every raw digit and closure; this
supersedes the earlier package's no-center scope without changing any
frozen predecessor file.

```sh
python3 scripts/certify_odd_late_critical.py
python3 scripts/validate_odd_late_critical.py
python3 -m unittest tests.test_odd_late_critical -v
```

The frozen predecessor is results/spatial_checkpoint_verification.json,
SHA-256 7f795005548805b0668efddf4977f02bd1b93d4664380b85ca289382b26c67d1.
All 3408 non-overview bindings are preserved; every package file is new.
