# Two-column root barriers and long local windows in odd bases

## Results and scope

The [signed-root visit lemma](odd-pulse-root-visit-occupancy.md) guarantees
one visit to the Q root or its complement before the second critical
boundary. This note analyzes the columns around that visit. Two different
results depend on its relative phase parity.

* At an even visit, a surviving raw path through the preceding column and
  the root column must have root memory of absolute value at least m-6.
  This remains true after arbitrary earlier outer boundary contacts.
  Without earlier contacts, the preceding column forces exactly the
  occupancy killed at the root, except for two residues that cause a
  first boundary hit.
* At an odd visit, there are arbitrarily long, explicitly constructed,
  two-sided local raw paths with small linear memory. Their reference
  windows can lie on actual stationary-positive, two-critical,
  valuation-two root cycles. Thus no fixed-size root barrier can follow
  from local legality, the common modulo-four class, and the absolute
  linear memory bounds stated here alone.

The second result does **not** prove that these local paths are reached
from the critical pulse seed. The exact memory at a visit is determined
by that preceding history; setting it to a small admissible value does
not establish reachability. Neither result proves uniform extinction,
a third reset, or ordinary Lychrel existence.

Throughout b=2m+1, m>=27, m=3 modulo four, and N=4m+9. The root coordinate
is R=5/2 and critical A has coordinate -3/4. Use the frozen pulse reduction
and the pathwise lift

    2rho = 2r+s+h*m,  h odd,
    s'=-s+2epsilon+4z,  z=E-f,
    |s_t|<=6t-11,

with the sharper |s_t|<=2t-3 when there have been no exceptional switches.
The exact scalar existence quotient is only used before a first boundary.
The raw necessary normalized law is used where prior contacts are allowed.

## 1. The overlooked preceding column at an even visit

The reference immediately before R has coordinate -5/4. Since N=1 modulo
four, its representative is (N-5)/4=m+1, namely the ordinary C state

    (c,d,r)=(1,0,m-1).

The root is (0,0,1), with successor (0,1,2m-3). Substituting these states
in the phase-dependent output formula gives the complete two-column data:

| Relative root-visit parity | Preceding C | Root C |
| --- | ---: | ---: |
| even | 0 | 3m-1 |
| odd | 2m+1 | m-2 |

Each column allows its C and C+m. At an even visit the first column reads
0 or m. If its source and target are strictly interior and no boundary
has yet occurred, the root value is between 1 and m-1. Indeed it equals
y-rho for y in {0,m} and an interior positive source. Thus it has lower
occupancy L, never U or F.

For a root value q<=m-3, the next smaller difference is
3m-1-q>=2m+2, and the larger difference is greater still. Both are
illegal. The only surviving first-boundary possibilities from such a
boundary-free prefix are

    q=m-2 -> target -1,
    q=m-1 -> target 2m.

The earlier one-column table permitted U and F as hypothetical incoming
occupancies; the preceding C=0 column excludes them. This is why simply
observing a forward F -> U -> F path at the root does not refute the
two-column barrier.

## 2. The even barrier remains useful after earlier endpoints

Allow the preceding raw source to have any normalized value in [-1,b].
For a legal raw edge, the target is the endpoint exchange of y-rho:
-1 and b exchange, while all other legal differences remain unchanged.
With y in {0,m}, every root-layer target therefore belongs to

    {0,1,...,m+1} union {b}.                            (1)

This is a necessary overapproximation; not every value is claimed to
have every raw carry fiber. The target -1 would require difference b,
but y-rho<=m+1<b, so it cannot occur. All other nonexceptional targets
are at most m+1, and difference -1 can produce b.

For a target in [0,m+1] to survive the root column, its smaller difference
3m-1-rho must be at most b. Hence rho>=m-2. The exceptional target b may
also survive. Consequently a raw path through both columns necessarily
has root value in the five-element set

    V={m-2,m-1,m,m+1,b}.                              (2)

At the root r=1, the lifted identity requires

    s=2rho-2-h*m,  h odd.

For the five values in (2), the minimum possible |s| over all odd h is,
respectively,

    m-6, m-4, m-2, m, m.                              (3)

These are distances from 2m-6, 2m-4, 2m-2, 2m, and 4m to the odd
multiples of m. Thus every raw history with |s|<m-6 dies within these
two columns. No free-second-carry assumption is used.

Complementation sends rho to 2m-rho, s to -s, and V to

    {m+2,m+1,m,m-1,-1}.

It proves the identical memory barrier at the complemented root. For
its boundary-free version the preceding column forces U, which the
root column kills except at the corresponding two first-boundary residues.

Let t be the even relative phase of the signed-root visit. The available
pathwise bounds yield explicit sufficient conditions:

    6t<=m+4                    with arbitrary earlier boundary history;
    2t<=m-4                    with no exceptional switches so far.     (4)

The first is equivalent to 6t-11<m-6 and the second to 2t-3<m-6.
When (4) holds the frontier is empty at phase t+1. The mandatory visit
lies at t<=J-1, so this is at or before J. No proof that every even
visit satisfies (4) is supplied; controlling its accumulated memory
more sharply remains a possible route.

## 3. Exact forward neighborhoods and the failed one-sided argument

Write k for offset from an uncomplemented root. While
x_k=5*2^(k-1)<=m+1, the positive-offset reference is exactly

    k odd:  (c,d,r)=(0,1,2m+2-x_k),
    k even: (c,d,r)=(1,0,x_k-2),  k>=2.               (5)

At an even root visit the constants are high: C_0=3m-1, followed by
C_k=2m+x_k-1 for odd k and C_k=3m+1-x_k for even k>=2. For a hypothetical
bulk incoming F, the first two labels can be d,c, returning F and
changing q to q+5. At subsequent even offsets 2j the no-wrap residue is

    q_(2j)=q_0+(5/2)*4^j-2j-3.

This gives long forward survivor segments for sufficiently large m.
Their initial F is excluded by Section 1 when the preceding column is
included and the path remains boundary-free. The failed forward-only
argument is retained here because it misses exactly the needed occupancy
correlation.

At an odd root visit, the constants instead are low:

    C_0=m-2,
    C_k=x_k-1       for odd k,
    C_k=m+1-x_k     for even k>=2.                   (6)

Now there is a selected forward path starting at root memory s=-1,
height h=1, and rho_0=(m+1)/2. Set

    rho_k=(m-1)/2-x_k+k+2,  k odd,
    rho_k=(m+1)/2+x_k-k-2,  k even>=2.               (7)

Choose output bit beta_k=0 at even k, including zero, and beta_k=1 at
odd k. Direct subtraction using (6) proves

    rho_k+rho_(k+1)=C_k+beta_k*m.

Its exact memory and height are

    s_k=(-1)^(k+1)*(2k-1),  k>=1,
    h_k=-3 for odd k,  h_k=1 for even k.             (8)

The root has s_0=-1 and h_0=1. If a length T satisfies

    m>=20*2^T+64T+256,                              (9)

all reference and selected scalar values in this forward window are
strictly interior. In particular x_k<=m/8, and the linear corrections
in (7) cannot erase the interior margins. The window can have length
of order log m. By the exact interior-fiber lemma, every selected scalar
edge lifts to legal raw columns; this is not a formal limiting model.

## 4. An exact backward six-phase construction at an odd visit

To include the preceding columns, fix a depth H>=2 and impose

    m=3 modulo 2^H,  m>=64H+256.                    (10)

Then N=21 modulo 2^(H+2). Let j>=0 denote backward depth, so its offset
from the root is -j. For j=6q+r, r in {0,...,5}, use the following table:

| r | z_r | First carries (c,d) | h_r | s_r | beta_r for -j -> -j+1 |
| ---: | ---: | --- | ---: | ---: | ---: |
| 0 | 13 | (0,0) | 1 | -1 | 1 |
| 1 | 4 | (1,0) | 1 | 3 | 0 |
| 2 | 19 | (0,1) | -1 | -5 | 0 |
| 3 | 1 | (1,0) | 3 | 7 | 0 |
| 4 | 10 | (1,1) | -1 | -7 | 1 |
| 5 | 16 | (0,1) | -1 | 5 | 1 |

The beta entry at j=0 is unused; the root's forward output is the
one in Section 3. Define exact coordinates and memories by

    a_j=(z_r*2^(j+1)-5*(-1)^j)/21,
    w_(-j)=(a_j*N+5*(-1)^j)/2^(j+1),
    s_(-j)=s_r-4q*(-1)^r,
    rho_(-j)=r_(-j)+(s_(-j)+h_r*m)/2.               (11)

The values z_r form the inverse -2 orbit of 5/2 modulo 21. Thus a_j
is an integer. Condition (10) makes w_(-j) an integer for j<=H, because
N=21 modulo 2^(j+1). These coordinates lie in [0,N), represent
R*(-2)^(-j), and decode to the first-carry classes in the table.

Here are explicit bounds verifying that decoding, rather than assuming
modular coordinates are legal carry states. The coefficient of m in
r_(-j), before the exponentially decreasing correction, is respectively

    10/21, 16/21, 34/21, 4/21, 40/21, 22/21.

The correction is -(-1)^j*(10/21)*2^(-j), and the remaining constant
has absolute value less than three. The special j=0 and j=1 values are
exactly r=1 and r=m-1. For j>=2 these bounds put the A and C entries
strictly between 0 and m and the B and D entries strictly between m
and 2m, with the named first carries. For example the closest B lower
margin is m/21-3, positive by (10); the largest D coefficient is 40/21.
The initial C at j=1 is the legal endpoint of its class, r=m-1.

Adding h_r*m/2 changes the six leading coefficients to

    41/42, 53/42, 47/42, 71/42, 59/42, 23/42.

Including the exponential correction, they all lie in [1/2,7/4] for
j>=0. Also |s_(-j)|<=2j+1. Therefore

    m/2-H-7/2 <= rho_(-j) <= 7m/4+H+7/2,

which lies strictly in [1,2m-1] under (10). This proves legality of
every selected normalized value with an explicit margin.

For the edge from -j to -j+1, the global parity is odd-j. Substitution
in the table checks both switch-free recurrences

    s'= -s+2epsilon,
    h'= 2K+2beta-h,

where K=1-3d at even phases and K=d-1 at odd phases. For example the
six height images are -1,1,1,-1,3,-1, respectively: each is the height
in the preceding residue class. The six memory identities follow from
the displayed s_r and the four-unit drift per backward six-block.
Consequently (11) satisfies the exact scalar sum law for each chosen
output. Since all source and target values are interior, the frozen
interior-fiber lemma gives a full legal raw lift along the whole window.

Joining this backward path to (7) yields a two-sided local raw survivor
of any prescribed radius W>=2 whenever

    m=3 modulo 2^W,
    m>=20*2^W+64W+256.                              (12)

The root memory is -1 and all other memories are bounded by
2|offset|+1. Complementation gives the same construction around -R,
with memory and height signs reversed.

## 5. Qualifying reference cycles with these local neighborhoods

The local construction is not confined to unclassified bases. An explicit
odd-root family is

    p=6661,
    N=p^k,
    b=(p^k-7)/2,
    L=2220*p^(k-1).                                 (13)

The primality of 6661 is checked by trial division through 81. The complete
small order and lifting certificate is

    2220=2^2*3*5*37,
    (-2)^2220=1 modulo p,
    (-2)^(2220/q)=6660,5312,2144,3468 modulo p
        for q=2,3,5,37,
    (-2)^2220=1+1751*p modulo p^2,
    (-2)^1560=3/5 modulo p,
    5^2220=5312 != 1 modulo p.                       (14)

The nonzero lifting coefficient gives ord_(p^k)(-2)=L by binomial
expansion, exactly as in the frozen prime-power family proof. The subgroup
contains all principal units, so 3/5 remains in it. Its exponent reduces
to 1560 modulo 2220, and is consequently even (indeed zero modulo four).
Thus critical A has root-relative phase e-1 odd, and both signed-root
visits have odd relative phase from critical A. The order has 2-adic
valuation two, so its halfway power is -1. There are exactly two critical
coordinates. Positivity follows because the last certificate in (14)
excludes 5 from the signed powers of two already modulo p.

Since p=1+4*1665 and 1665 is odd, binomial expansion and successive
squaring give

    v2(p^a-1)=2+v2(a),  a>=1.

Therefore powers of p exhaust all residues congruent to one modulo four
at every power-of-two modulus. For every W>=2 there is one exponent
class modulo 2^W for which

    p^k=21 modulo 2^(W+2).                           (15)

It has k=1 modulo four. Thus (15) supplies infinitely many valuation-two
members of (13), with m=3 modulo 2^W. Choosing k sufficiently large
within that class enforces (12).

One can also place the selected window strictly between the critical
sites with enough room for the absolute-phase memory bounds. If a signed
root is at distance h from critical A or D, clearing powers of two in
its coordinate equation forces N to divide a nonzero integer of absolute
value at most 10*2^h+3. Hence choose the same exponent class still larger
so that

    N>10*2^(2W+3)+3.                                (16)

The mandatory signed-root visit then has distance greater than 2W+3
from both critical ends of the half-cycle. Its radius-W window lies
inside the usable interval through J. If t is its relative phase,
all selected memories satisfy the global necessary bounds
|s_(t+k)|<=2(t+k)-3: for negative k=-j use |s|<=2j+1 and t>2W+3.
They also have the required reference-dependent class modulo four,
checked directly by (8) and (11).

Thus even on actual qualifying reference cycles, local raw legality,
the common modulo-four class, and these absolute linear memory bounds do
not force extinction in a universal fixed-size neighborhood of the
mandatory signed-root visit. The construction does not match the exact
accumulated memory imposed by the critical seed, and does not establish
that its initial raw row is in the seed frontier. Nor is compatibility
with the centered correction band |s-s^0|<=4*floor((t-2)/3) from the
[new cocycle theorem](odd-pulse-critical-root-cocycle.md) asserted.
That correlation
remains the unresolved issue. For qualifying bases the argument guarantees
arbitrarily long finite windows; it makes no uniform claim that their
two-sided length is a fixed fraction of log m. The forward segment alone
has the logarithmic lower bound from (9).

## 6. Checks, discarded approaches, and reproduction

The implementation generates the explicit witnesses and only uses modular
powers to find exponent classes in (15); it need not construct enormous
bases for that calculation. Seven focused tests check the following:

* Literal raw two-column relations in two small bases obey (1)-(3),
  including all legal incoming raw rows and their earlier-boundary values.
* The preceding constants and both sufficient timing inequalities agree
  with the exact reference formulas.
* Selected two-sided windows and their complements lift column by column
  using the independent frozen sum/difference raw solver.
* The complete small prime/order certificate, the dyadic exponent classes,
  and local windows on three qualifying prime-power moduli pass.

A preliminary directed backward-residue search suggested m=3 modulo
powers of two and the six-phase pattern. That finite search is not the
proof: the exact formulas, carry ranges, and selected output bits in
(10)-(11) replace it. The one-sided even-phase survivor was rejected for
the reason in Section 1. The odd two-sided construction survives that
correction, but only as a local path with explicitly stated reachability
limits.

```sh
python3 -B -m unittest tests.test_odd_pulse_root_window -v
```

No file bound by the frozen lift-atlas checkpoint is changed. The stronger
even-root barrier and the odd local obstruction are separate results;
neither is promoted to a uniform pulse-tail theorem.
