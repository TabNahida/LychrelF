# Two coprime sieves for one digit of growth

**Theorem.** Put T=log log log X, using natural logarithms and
taking X sufficiently large. At fixed period p, the number of
bases b<=X with a one-constant-run return of growth one is

    O_p(X/T^2).

This strengthens the [one-sided estimate](one-overflow-density.md)
by an additional factor of order T. At period three this covers
every possible growth rate. There is also a result for a **growing
range of periods**. If P=P(X)=o(T^2), the number of bases b<=X
admitting any such return with p<=P is o(X). The proof allows
arbitrary finite end lengths and requires no palindrome test.

Use n=b-1, L=2^(p-1), D=L-1, B=2L-1. Periods one and two
are [impossible](one-run-period-three.md). A middle fraction
d/n=a/m in lowest terms has m>1 dividing B, so m is coprime
to both L and D. Moreover m^2 divides n by the digit-sum test.
In the following argument fix a/m.

The [outward sieve](one-overflow-density.md) starts at the middle
and reads digits of n/m in radix L. Here we start at the exterior
and read digits of n in radix **D**. For a given depth these
arithmetic conditions are independent on full residue blocks
by coprimality. We do not assume statistical independence between
paths, or between arbitrary events in reverse-and-add.

## 1. Beginning at the exterior

Index the cuts inwards by i=0,1,..., with 0 the canonical exterior.
Use the [packed carry definitions](one-overflow-congruence.md#1-exact-transport-across-a-layer).
Write t_i,h_i for the two ordinary carry integers in [0,D] and
C_i,Z_i for the overflow low carry and deferred offset. Put
U_i=Z_i+C_i. At the exterior these entries all vanish.
At one layer suppress the subscript i for the **outer** cut and
use a plus sign for the inner cut. Let f be the outgoing high
carry at the overflow and q_s its input sum, s=p-1. Set

    V=q_s-n C_+.

The phase-zero digits are V-C_++C and U-C+f. Thus -1<=V<=n+1
and q_0=V+U+f-C_+. The ordinary steps give

    q_s=L q_0+t+h_+ - b(t_+ + h).

Consequently, without any restriction on neutral columns,

    D V+h_+ = n(t_+ + h + C_+) - L U + t_+ + h - t - L(f-C_+).     (1)

If f=C_+, then V=U_+. At the exterior f=1. All ordinary
outgoing low bits are zero since their incoming low bits and
outgoing high bits vanish. If C_+=0 then q_s=n, so q_0=n+1,
impossible on the first ordinary row. This proves

    t_1=0,     C_1=1,     D U_1+h_1=n.                             (2)

## 2. The real map gives necessary conditions

Fix N>=1. For the first N+1 layers it is enough to assume

    n > 6 L m L^(N+1).                                             (3)

Start with v_1=1/D. The necessary rule at i=1,...,N is

    L v_i < r_i < L v_i+D,        r_i=2 h_i+C_(i+1),
    v_(i+1)=(r_i-L v_i)/D,       t_(i+1)=h_i,
    A_i=D U_i+h_i,                A_1=n,
    A_(i+1)=n r_i - L U_i + 2 h_i - t_i.                          (4)

Here is a justification of (4), including the cases where B
does not divide n. Initially the error |U_1-n v_1| is at most
one. In (1) provisionally take r=t_+ + h + C_+ and v_+=(r-Lv)/D.
In lowest terms v_i has denominator D^i and so the provisional
v_+ has denominator D^(i+1), since L is a unit modulo D. The
error |V-n v_+| is at most L/D times the preceding error plus
(2D+L)/D. Iteration, including the first layer, bounds it by

    (2D+L)((L/D)^(i+1)-1) < 3L (L/D)^(i+1).

By (3) the distance of n v_+ from either endpoint 0,n exceeds
this bound by more than 2L. Since -1<=V<=n+1, we must have
0<v_+<1 and 2L<V<n-2L. In particular q_s is separated by
more than 2L from 0,n,2n. An unequal overflow requires q_s=n.
An unequal ordinary row produces the sum n. After the last such
row, either q_s=n or the next ordinary row produces two zeros
or two copies of n. In the remaining ordinary rows the distance
to that extreme doubles with an additive error of at most two
per row, hence stays below 2L. This also is impossible.

We have proved f=C_+, t_+=h, and V=U_+, justifying (4) by
induction. No stable cut can occur this early, since the distance
between a/m and v_i is at least 1/(m D^i). Equivalently one
could extend a finite accepting path by stable padding loops.

## 3. One on average, including ties

Read the least significant radix-D digits of n first. Before
choosing r_i, each path of i-1 symbols fixes one residue of n
modulo D^(i-1). Changing n by s D^(i-1) changes A_i by
s lambda_i, with

    lambda_i=D^i v_i,      lambda_1=1,
    lambda_(i+1)=D^i r_i-L lambda_i.

This follows by substitution into (4), with all earlier chosen
h's held fixed. Every lambda_i is a unit modulo D. Exactly D
successive integers lie in the open interval (4). Each symbol r
determines h_i=floor(r/2), and therefore **one** next digit of n
by A_i=h_i modulo D. Both 0 and D are legitimate carry integers
with the same residue. Always subtract the chosen h_i to obtain
U_i=(A_i-h_i)/D. Taking the ordinary remainder alone could lose
a branch.

Count symbol paths, including multiplicities. The sum of the
populations at the D children of a parameter prefix is D times
the population at the prefix. In particular the mean population
is one at every depth. These statements concern the necessary
model, for which we impose only (4) and the residue test.

## 4. A uniform bound for survival

After at least H digits, n modulo D^H is fixed. At any one
surviving path its next H digits can place A_i in any residue
modulo D^H by the unit property. Consider (4) for a fixed n
in this local model, with initial v in (0,1) away from points
j/L^s. At each step the chosen h must be A modulo D, and the
update spends one digit of A precision. The maximum over A is
independent of the starting t. Changing A by D times a suitable
integer compensates any change of t in the next A, since L
is a unit. Every choice of a symbol in the open interval can be
realized by one next digit, also for the local model.

Let P_H be the largest population over v and initial A modulo
D^H for this n. We give details of the argument since the roles
of the two radices are reversed from the outward sieve. As A
varies, the descendants after s steps have real coordinates y
given by the full grid

    D^s y = (-L)^s v modulo one,        0<y<1.                     (5)

The D choices from each parent are distinct, and multiplication
by L preserves the distinctness modulo one of parents on the
preceding grid. Thus there is exactly one path to each point.
The maxima are nondecreasing by averaging and P_0=1. Each
inequality through depth H changes only at a multiple of 1/L^H.
A maximizing residue therefore attains P_H on an entire open
interval I of length L^(-H), omitting grid points.

We claim P_(2H+1)>P_H. Otherwise every extension of this residue
through depth 2H+1 has population P_H on I by the mean and the
maximum. Choose one path of length H. Its final y varies in an
interval of length D^(-H). Put j=H+1. As L^j>2 D^H this interval
contains an interior y_*=a_*/L^j with L not dividing a_*.
No other path at depth H has a grid crossing at the corresponding
starting v. Its coordinate differs by a nonintegral multiple
of 1/D^H, so it cannot have denominator dividing a power of L.

From y_* the first possible change occurs at the j-th step.
In (5) exactly one descendant at step j-1 has integral L times
its coordinate. It is q/L for the unique 1<=q<L satisfying

    D^(j-1) q = (-1)^(j-1) a_* modulo L.

Its path belongs to one extension of the maximizing residue.
Crossing the indicated point exchanges one final symbol for
another at distance D. Their required h values differ by
(D-1)/2 or (D+1)/2, both nonzero modulo D since D>=3. Thus
some extension has different populations immediately on the
two sides. This contradicts constancy and proves the claim.

Now H=2^K-1 gives P_H>=K+1. From any allowed starting v, spend
2H steps to enter I, possible by (5) and D^(2H)>L^H for H>=1.
The next H steps achieve that maximum. The actual v's in (4)
stay off the excluded grids. No other paths can reduce the count.

Among all residues of n modulo D^N at most 1/(K+1) of them
ever have population above K. Indeed the first such prefixes
are disjoint, each has conditional final mean at least K+1,
and the total mean is one. Of the remaining positive prefixes
after the first H digits, at least one extension per block of
3H digits forces a population above K. The fraction of residues
surviving to depth N>=H is therefore at most

    1/(K+1) + (1-D^(-3H))^floor((N-H)/(3H)).                     (6)

## 5. Combining the tests

Take N=floor(log X/(2 log(LD))). The residues of n/m modulo
L^N and n modulo D^N are independent on each full block of
(LD)^N values of n/m. The same holds if we use n=m^2 k and
take full blocks of k. All multipliers are units in their
respective radices. Use the same integer

    K = floor(log_3((log_L N)/12))

for (6) and for the [outward bound](one-overflow-density.md#5-counting-the-surviving-parameters).
Both block lengths 3(2^K-1) and 2(3^K-1) are at most
(log_L N)/4. Thus each cost of forcing a large population is
at least N^(-1/4) and each survival bound is O(1/K). For fixed
p, K is of order T. Condition (3) implies the outward size
condition too. The excluded small bases and one incomplete
residue block contribute O_p(sqrt(X)). Multiplication of the
two survival bounds proves the first assertion.

For the second assertion it suffices to consider 3<=p<=P<=T^2.
Uniformly on this range L,m<=2^(T^2), N has order (log X)/p,
and K has order T with absolute constants. The total cost of
small bases and incomplete blocks, even counting every fraction
at every period separately, is at most X^(1/2+o(1)). For any
fixed M, there are fewer than M^2 fractions with denominator
at most M. Their union over the P periods has size at most

    O(M^2 P X/T^2) + X^(1/2+o(1)).

All remaining bases have m^2 dividing n for some m>M, with
no need to count periods. There are at most X sum_(m>M) m^(-2)
<=X/M such bases. Take X to infinity with P=o(T^2), then
M to infinity. This proves density zero with the stated moving
period bound.

Neither this result nor the two tests settle infinitude at a
fixed period, the union over all periods, or density for returns
of growth two or more. In particular, two overflow entries can
require two simultaneous low bits while a new parameter digit
sets only one independent parity. The one-dimensional mean
calculation cannot simply be repeated on each entry.

## 6. Verification

The [control script](../scripts/verify_two_sided_density.py)
uses actual column equations for the inward steps, including
the exterior. It also checks real grids, ties, population means
and independence on complete simultaneous residue blocks. These
finite tests illustrate the proof and are not used in the limit.

```sh
python3 -B scripts/verify_two_sided_density.py
```
